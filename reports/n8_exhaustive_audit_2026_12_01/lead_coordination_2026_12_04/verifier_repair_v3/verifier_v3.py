#!/usr/bin/env python3
"""Independent exact verifier for delivered comparable-study records only.

No trajectories are generated. Recorded cascade edges are recomputed from the
exact InWay predicate and maximum nextOpening rule. Outcomes distinguish a
window landing, a valid later landing when the saved window set is empty, an
unresolved recorded cutoff, and a genuine record/predicate error.
"""
import argparse
import csv
import gzip
import json
from fractions import Fraction as F
from pathlib import Path

WINDOWS = ((F(1), F(7)), (F(9), F(15)))


def q(s):
    return F(str(s))


def ceilq(x):
    return -((-x.numerator) // x.denominator)


def floorq(x):
    return x.numerator // x.denominator


def dist_int(x):
    lo = x.numerator // x.denominator
    frac = x - lo
    return min(frac, 1 - frac)


def in_way(d, r):
    return dist_int(d * r / 8) < F(1, 8)


def next_opening(d, r):
    return (8 * ceilq(d * r / 8 - F(1, 8)) + 1) / d


def is_lonely(g, r):
    return all(dist_int(d * r / 8) >= F(1, 8) for d in g)


def in_window(r):
    return any(a <= r <= b for a, b in WINDOWS)


def exact_clear_windows(g):
    """Intersect closed clear bands exactly; retain singleton endpoints."""
    parts = list(WINDOWS)
    for d in sorted(set(g)):
        nxt = []
        for a, b in parts:
            lo = ceilq((d*a - 7) / 8)
            hi = floorq((d*b - 1) / 8)
            for k in range(lo, hi + 1):
                left, right = max(a, F(8*k + 1, 1) / d), min(b, F(8*k + 7, 1) / d)
                if left <= right:
                    nxt.append((left, right))
        parts = nxt
    return parts


def classify_outcome(fix, is_clear, clear_window_empty, unresolved=False):
    """Classify a tool result after the exact predicates were independently checked."""
    if unresolved:
        return "unresolved_recorded_cutoff"
    if fix is None or not is_clear:
        return "genuine_error"
    if in_window(fix):
        return "window_landing" if not clear_window_empty else "genuine_error"
    return "empty_window_valid_later_landing" if clear_window_empty else "genuine_error"


def _verify_trace_impl(row):
    """Return outcome and exact edge count; never computes a new trajectory."""
    errors = []
    if not isinstance(row, dict) or not all(k in row for k in ("g", "clear", "cascade")):
        return {"outcome": "genuine_error", "errors": ["missing required row fields"], "edges": 0}
    if not isinstance(row["g"], (list, tuple)) or len(row["g"]) != 7:
        return {"outcome": "genuine_error", "errors": ["g must be a seven-element list/tuple"], "edges": 0}
    if not isinstance(row["clear"], dict):
        return {"outcome": "genuine_error", "errors": ["clear must be an object"], "edges": 0}
    if not all(k in row["clear"] for k in ("empty", "smallest")):
        return {"outcome": "genuine_error", "errors": ["clear is missing required fields"], "edges": 0}
    if not isinstance(row["clear"].get("empty"), bool):
        return {"outcome": "genuine_error", "errors": ["clear.empty must be boolean"], "edges": 0}
    if row["clear"].get("smallest") is not None and not isinstance(row["clear"].get("smallest"), str):
        return {"outcome": "genuine_error", "errors": ["clear.smallest must be a rational string or null"], "edges": 0}
    if not isinstance(row["cascade"], dict) or "trace" not in row["cascade"] or "fix" not in row["cascade"]:
        return {"outcome": "genuine_error", "errors": ["missing required cascade fields"], "edges": 0}
    if not isinstance(row["cascade"]["trace"], list):
        return {"outcome": "genuine_error", "errors": ["cascade.trace must be a list"], "edges": 0}
    if row["cascade"]["fix"] is not None and not isinstance(row["cascade"]["fix"], str):
        return {"outcome": "genuine_error", "errors": ["cascade.fix must be a rational string or null"], "edges": 0}
    try:
        g = tuple(q(x) for x in row["g"])
    except (TypeError, ValueError, ZeroDivisionError):
        return {"outcome": "genuine_error", "errors": ["g contains a malformed rational"], "edges": 0}
    if any(d <= 0 for d in g):
        return {"outcome": "genuine_error", "errors": ["tuple must contain seven positive readings"], "edges": 0}
    clear = row["clear"]
    parts = exact_clear_windows(g)
    actual_empty = not parts
    if clear.get("empty") != actual_empty:
        errors.append("recorded window emptiness disagrees with exact closed-band intersection")
    if (not actual_empty and clear.get("smallest") is None) or (actual_empty and clear.get("smallest") is not None):
        errors.append("clear.smallest presence disagrees with exact window emptiness")
    if clear.get("smallest") is not None and (not parts or q(clear["smallest"]) != parts[0][0]):
        errors.append("recorded smallest window point disagrees with exact intersection")
    trace = row["cascade"].get("trace")
    if not isinstance(trace, list) or not trace:
        return {"outcome": "genuine_error", "errors": ["missing or empty trace"], "edges": 0}
    # Study trace variable is R=8t, so its canonical initial value is 1.
    expected_r = F(1)
    ended_cutoff = False
    for pos, entry in enumerate(trace):
        label = f"trace[{pos}]"
        try:
            required = ("n", "R", "active_indices", "active_readings", "target", "setters", "setter_readings", "isMove")
            if not isinstance(entry, dict) or any(k not in entry for k in required):
                errors.append(f"{label}: missing fields or non-object entry")
                break
            if (not isinstance(entry["n"], int) or isinstance(entry["n"], bool)
                    or not isinstance(entry["R"], str)
                    or not isinstance(entry["active_indices"], list)
                    or not all(isinstance(x, int) and not isinstance(x, bool) for x in entry["active_indices"])
                    or not isinstance(entry["active_readings"], list)
                    or not all(isinstance(x, str) for x in entry["active_readings"])
                    or not isinstance(entry["setter_readings"], (list, type(None)))
                    or (entry["setter_readings"] is not None and not all(isinstance(x, str) for x in entry["setter_readings"]))
                    or not isinstance(entry["setters"], (list, type(None)))
                    or (entry["setters"] is not None and not all(isinstance(x, int) and not isinstance(x, bool) for x in entry["setters"]))
                    or not isinstance(entry["isMove"], (bool, type(None)))
                    or (entry["target"] is not None and not isinstance(entry["target"], str))):
                errors.append(f"{label}: malformed field/container types")
                break
            n = entry["n"]
            r = q(entry["R"])
            if n != pos or r != expected_r:
                errors.append(f"{label}: index/current instant mismatch")
            active = [i for i, d in enumerate(g) if in_way(d, r)]
            if entry.get("active_indices") != active:
                errors.append(f"{label}: active-index mismatch")
            ar = [str(g[i]) for i in active]
            if entry.get("active_readings") != ar:
                errors.append(f"{label}: active-reading mismatch")
            if not active:
                if entry.get("target") != str(r) or entry.get("setters") != [] or entry.get("setter_readings") != [] or entry.get("isMove") is not True:
                    errors.append(f"{label}: incorrect fixed IsMove record")
                if pos != len(trace) - 1:
                    errors.append(f"{label}: records continue after fixed point")
                break
            if pos == len(trace) - 1 and entry.get("target") is None:
                if entry.get("setters") is not None or entry.get("setter_readings") is not None or entry.get("isMove") is not None:
                    errors.append(f"{label}: malformed unresolved-cutoff record")
                ended_cutoff = True
                break
            openings = {i: next_opening(g[i], r) for i in active}
            target = max(openings.values())
            setters = [i for i in active if openings[i] == target]
            if q(entry.get("target")) != target:
                errors.append(f"{label}: target is not maximum active opening")
            if entry.get("setters") != setters:
                errors.append(f"{label}: setter/tie list mismatch")
            sr = sorted(set(str(g[i]) for i in setters))
            if entry.get("setter_readings") != sr:
                errors.append(f"{label}: setter-reading list mismatch")
            if entry.get("isMove") is not True or target <= r:
                errors.append(f"{label}: invalid IsMove/order record")
            expected_r = target
        except (KeyError, TypeError, ValueError, ZeroDivisionError) as exc:
            errors.append(f"{label}: malformed field ({type(exc).__name__})")
            break
    fix_text = row["cascade"].get("fix")
    if fix_text is not None:
        try:
            fix = q(fix_text)
            if ended_cutoff or q(trace[-1]["R"]) != fix or trace[-1].get("target") != str(fix):
                errors.append("fix does not match recorded fixed endpoint")
            if not is_lonely(g, fix):
                errors.append("recorded fix is not LonelyAt")
            if clear.get("smallest") is not None and q(clear["smallest"]) != fix:
                errors.append("fix differs from recorded window minimum")
            outcome = classify_outcome(fix, is_lonely(g, fix), actual_empty)
        except (TypeError, ValueError, ZeroDivisionError):
            errors.append("malformed fix field")
            outcome = "genuine_error"
    elif ended_cutoff:
        outcome = "unresolved_recorded_cutoff"
    else:
        errors.append("no fixed endpoint and no explicit cutoff")
        outcome = "genuine_error"
    if errors:
        outcome = "genuine_error"
    return {"outcome": outcome, "errors": errors, "edges": max(0, len(trace) - 1)}


def verify_trace(row):
    """Malformed inputs become a classified error, never an uncaught schema exception."""
    try:
        return _verify_trace_impl(row)
    except Exception as exc:
        return {"outcome": "genuine_error", "errors": [f"malformed record ({type(exc).__name__})"], "edges": 0}


def family(h, s):
    return (len(h) == 7 and h[0] == s and all(a <= b for a, b in zip(h, h[1:]))
            and h[6] > 51*s and h[5] > 17*s and 3*h[4] < 25*h[3]
            and h[5] < 6*h[4] and h[6] < 7*h[5]
            and h[6] < 27*h[4] and h[6] < 75*h[3])


def expected_shell_count(s, h4):
    """Independent integer count from the strict family inequalities."""
    total = 0
    for h3 in range(max(s, 3*h4//25 + 1), h4 + 1):
        n = h3 - s + 1
        lower_choices = n * (n + 1) // 2  # s <= h1 <= h2 <= h3
        tail_choices = 0
        for h5 in range(max(h4, 17*s + 1), 6*h4):
            # h6 is integer in [max(h5,51s+1), min(7h5,27h4,75h3)-1].
            tail_choices += max(0, min(7*h5, 27*h4, 75*h3) - max(h5, 51*s + 1))
        total += lower_choices * tail_choices
    return total


def shell_manifest_errors(s, bound, shell_records, observed_counts):
    expected_ids = list(range(s, bound + 1))
    if not isinstance(shell_records, list):
        return ["shell list is not an array"]
    ids = [x.get("h4") if isinstance(x, dict) else None for x in shell_records]
    errors = []
    if ids != expected_ids:
        errors.append("missing, duplicated, or out-of-order primary shell rows")
    for h4 in expected_ids:
        want = expected_shell_count(s, h4)
        declared = [x.get("count") for x in shell_records if isinstance(x, dict) and x.get("h4") == h4]
        if declared != [want] or observed_counts.get(h4, 0) != want:
            errors.append(f"shell {h4} expected/declared/observed count mismatch")
    return errors


def trace_binding_errors(row, index_to_tuple, selected_groups, s):
    if not isinstance(row, dict) or not isinstance(row.get("index"), int) or isinstance(row.get("index"), bool):
        return ["selected trace index is malformed"]
    idx = row["index"]
    if idx not in index_to_tuple:
        return ["selected trace index absent from primary table"]
    errors = []
    try:
        expected_h = index_to_tuple[idx]
        h = tuple(row["h"])
        if h != expected_h:
            errors.append("trace tuple differs from primary tuple at this exact index")
        if tuple(F(x) for x in row["g"]) != tuple(F(v, s) for v in expected_h):
            errors.append("trace readings differ from primary tuple at this exact index")
        groups = row["groups"]
        if not isinstance(groups, list) or not all(isinstance(x, str) for x in groups) or len(groups) != len(set(groups)):
            errors.append("trace groups are malformed or duplicated")
        elif set(groups) != selected_groups[idx]:
            errors.append("trace groups differ from selection at this exact index")
    except (KeyError, TypeError, ValueError, ZeroDivisionError):
        errors.append("malformed trace tuple/readings/groups")
    return errors


def validate_dataset(root, label, s):
    try:
        summary = json.loads((root / f"{label}_summary_v1.json").read_text())
    except (OSError, json.JSONDecodeError) as exc:
        raise ValueError(f"{label}: malformed summary ({type(exc).__name__})") from exc
    if not isinstance(summary, dict):
        raise ValueError(f"{label}: summary must be an object")
    primary = root / f"{label}_tuples_v1.tsv.gz"
    try:
        bound = int(summary["computed_h4_bound"])
        with gzip.open(primary, "rt", newline="") as stream:
            reader = csv.DictReader(stream, delimiter="\t")
            required = {"index", "denominator", *(f"h{i}" for i in range(7)), "empty", "clear_length", "smallest_R", "components"}
            if not reader.fieldnames or not required.issubset(reader.fieldnames):
                raise ValueError(f"{label}: primary table missing required columns")
            index_to_tuple, seen_tuples, lengths, empty_rows, counts = {}, set(), [], [], {}
            for row in reader:
                idx = int(row["index"])
                h = tuple(int(row[f"h{i}"]) for i in range(7))
                if idx != len(index_to_tuple) + 1 or idx in index_to_tuple:
                    raise ValueError(f"{label}: duplicate/nonconsecutive primary index {idx}")
                if h in seen_tuples:
                    raise ValueError(f"{label}: duplicate tuple at index {idx}")
                if not family(h, s) or int(row["denominator"]) != s:
                    raise ValueError(f"{label}: tuple/scope failure at index {idx}")
                if h[4] > bound:
                    raise ValueError(f"{label}: row outside delivered shell scope at index {idx}")
                if int(row["empty"]):
                    if row["smallest_R"] or F(row["clear_length"]) != 0 or int(row["components"]) != 0:
                        raise ValueError(f"{label}: malformed empty-set row {idx}")
                    empty_rows.append({"index": idx, "g": [str(F(v, s)) for v in h]})
                else:
                    r = q(row["smallest_R"])
                    if not in_window(r) or not is_lonely(tuple(F(v, s) for v in h), r):
                        raise ValueError(f"{label}: recorded minimum is not an exact closed-window clear point at {idx}")
                index_to_tuple[idx] = h
                seen_tuples.add(h)
                counts[h[4]] = counts.get(h[4], 0) + 1
                lengths.append((F(row["clear_length"]), idx))
    except (OSError, EOFError, csv.Error, KeyError, TypeError, ValueError, ZeroDivisionError) as exc:
        if isinstance(exc, ValueError) and str(exc).startswith(label + ":"):
            raise
        raise ValueError(f"{label}: malformed primary table ({type(exc).__name__}: {exc})") from exc
    if not isinstance(summary.get("count"), int) or isinstance(summary.get("count"), bool) or len(index_to_tuple) != summary["count"]:
        raise ValueError(f"{label}: primary row count disagrees with summary")
    shells = summary.get("shells")
    if not isinstance(shells, list):
        raise ValueError(f"{label}: shells must be a list")
    shell_errors = shell_manifest_errors(s, bound, shells, counts)
    if shell_errors:
        raise ValueError(f"{label}: {'; '.join(shell_errors)}")
    expected_counts = {h4: expected_shell_count(s, h4) for h4 in range(s, bound + 1)}
    if sum(expected_counts.values()) != len(index_to_tuple):
        raise ValueError(f"{label}: delivered box population differs from exact per-shell total")
    if empty_rows != summary.get("empty_tuples") or len(empty_rows) != summary.get("empty_count"):
        raise ValueError(f"{label}: actual empty tuple list/count mismatch")
    selected = {}
    for item in empty_rows:
        selected[item["index"]] = set(["empty"])
    if not isinstance(summary.get("smallest_200_indices"), list):
        raise ValueError(f"{label}: smallest_200_indices must be an array")
    if summary["smallest_200_indices"] != [i for _, i in sorted(lengths)[:200]]:
        raise ValueError(f"{label}: smallest-200 selection mismatch")
    for idx in summary["smallest_200_indices"]:
        if not isinstance(idx, int) or isinstance(idx, bool) or idx not in index_to_tuple:
            raise ValueError(f"{label}: malformed/out-of-scope smallest-200 index")
        selected.setdefault(idx, set()).add("smallest_200")
    for idx in range(997, summary["count"] + 1, 997):
        selected.setdefault(idx, set()).add("every_997th")
    if summary.get("selected_count") != len(selected):
        raise ValueError(f"{label}: selected_count mismatch")
    group_counts = {"empty": len(empty_rows), "smallest_200": len(summary["smallest_200_indices"]),
                    "every_997th": len(range(997, summary["count"] + 1, 997))}
    if summary.get("every_997th_count") != group_counts["every_997th"]:
        raise ValueError(f"{label}: every_997th_count mismatch")
    cascade_path = root / f"{label}_cascades_v1.jsonl"
    outcomes = {k: 0 for k in ("window_landing", "empty_window_valid_later_landing", "unresolved_recorded_cutoff", "genuine_error")}
    checked, visited = 0, set()
    observed_group_counts = {"empty": 0, "smallest_200": 0, "every_997th": 0}
    with cascade_path.open() as stream:
        for line in stream:
            try:
                row = json.loads(line)
            except json.JSONDecodeError as exc:
                raise ValueError(f"{label}: malformed JSON trace row") from exc
            if not isinstance(row, dict) or not isinstance(row.get("index"), int) or isinstance(row.get("index"), bool):
                raise ValueError(f"{label}: malformed selected trace container/index")
            idx = row["index"]
            if idx not in selected or idx in visited:
                raise ValueError(f"{label}: unexpected/duplicate selected trace {idx}")
            visited.add(idx)
            binding = trace_binding_errors(row, index_to_tuple, selected, s)
            if binding:
                raise ValueError(f"{label}: selected trace {idx}: {'; '.join(binding)}")
            for group in row["groups"]:
                observed_group_counts[group] += 1
            result = verify_trace(row)
            outcomes[result["outcome"]] += 1
            if isinstance(row.get("cascade"), dict) and isinstance(row["cascade"].get("trace"), list):
                checked += len(row["cascade"]["trace"])
            if result["errors"]:
                raise ValueError(f"{label}: trace {idx}: {'; '.join(result['errors'])}")
    if visited != set(selected):
        raise ValueError(f"{label}: selected trace coverage mismatch")
    if observed_group_counts != group_counts:
        raise ValueError(f"{label}: observed selected trace group totals mismatch")
    return {"dataset": label, "denominator": s, "primary_rows_unique_and_in_scope": len(index_to_tuple),
            "selected_traces_verified": len(visited), "recorded_instants_recomputed": checked,
            "outcomes": outcomes, "delivered_h4_bound": bound,
            "expected_per_shell_counts": expected_counts,
            "actual_empty_rows": len(empty_rows), "selection_group_counts": group_counts,
            "observed_trace_group_counts": observed_group_counts,
            "scope_note": "Tuple rows are numerical-envelope cases; all must be checked for SavedBandClearPoint before any noBand-only theorem could apply."}


def verify_outcome(row):
    return verify_trace(row)


def fixtures():
    # Synthetic tool records. These are schema tests, not study tuples or claims.
    def record(g, trace, fix, empty, smallest=None):
        return {"g": list(map(str, g)), "clear": {"empty": empty, "smallest": smallest},
                "cascade": {"trace": trace, "fix": None if fix is None else str(fix)}}
    g = tuple(map(F, (1, 2, 3, 4, 5, 6, 7)))
    # The exact R=1 fixed record is a synthetic simple window case.
    fixed = {"n":0,"R":"1","active_indices":[],"active_readings":[],"target":"1","setters":[],"setter_readings":[],"isMove":True}
    later_g = tuple([F(1)]*6+[F(8)])
    moved = {"n":0,"R":"1","active_indices":[6],"active_readings":["8"],"target":"9/8","setters":[6],"setter_readings":["8"],"isMove":True}
    later_fix = {"n":1,"R":"9/8","active_indices":[],"active_readings":[],"target":"9/8","setters":[],"setter_readings":[],"isMove":True}
    cutoff = dict(moved, target=None, setters=None, setter_readings=None, isMove=None)
    broken = dict(moved, target="1")
    tie_g = tuple([F(1)]*5+[F(8), F(8)])
    tie0 = {"n":0,"R":"1","active_indices":[5,6],"active_readings":["8","8"],"target":"9/8","setters":[5,6],"setter_readings":["8"],"isMove":True}
    tie1 = {"n":1,"R":"9/8","active_indices":[],"active_readings":[],"target":"9/8","setters":[],"setter_readings":[],"isMove":True}
    endpoint_g = tuple(map(F, (1,2,3,4,5,6,7)))
    endpoint = {"n":0,"R":"1","active_indices":[],"active_readings":[],"target":"1","setters":[],"setter_readings":[],"isMove":True}
    cases = {
        "window_landing": record(g, [fixed], F(1), False, "1"),
        "unresolved_cutoff": record(later_g, [cutoff], None, False, "9/8"),
        "incorrect_maximum": record(later_g, [broken], None, False, "9/8"),
        "tie_setters": record(tie_g, [tie0, tie1], F(9,8), False, "9/8"),
        "closed_endpoint": record(endpoint_g, [endpoint], F(1), False, "1"),
        "missing_fields": {"g": list(map(str,g)), "clear": {"empty":False}, "cascade":{"trace":[{"n":0}]}}
    }
    expected = {"window_landing":"window_landing", "unresolved_cutoff":"unresolved_recorded_cutoff", "incorrect_maximum":"genuine_error",
                "tie_setters":"window_landing", "closed_endpoint":"window_landing", "missing_fields":"genuine_error"}
    results = {}
    for name, row in cases.items():
        out = verify_outcome(row)
        if out["outcome"] != expected[name]:
            raise AssertionError(f"fixture {name}: {out}")
        results[name] = out
    ap_parts = exact_clear_windows(g)
    for endpoint in (F(1), F(7), F(9), F(15)):
        if not any(a <= endpoint <= b for a, b in ap_parts) or not is_lonely(g, endpoint):
            raise AssertionError(f"closed window endpoint failed: {endpoint}")
    results["closed_window_endpoints"] = {"checked": ["1", "7", "9", "15"], "tuple": "AP self-test input", "passed": True}
    later = classify_outcome(F(17), True, True)
    if later != "empty_window_valid_later_landing":
        raise AssertionError("later landing classifier fixture failed")
    results["empty_window_later_landing_classifier"] = {"outcome": later, "synthetic_predicate_input": True}
    cutoff_outcome = classify_outcome(None, False, True, unresolved=True)
    if cutoff_outcome != "unresolved_recorded_cutoff":
        raise AssertionError("cutoff classifier fixture failed")
    # Explicit activity corruption must be rejected (not interpreted as an outcome).
    bad_activity = record(later_g, [dict(moved, active_indices=[])], None, False, "9/8")
    out = verify_outcome(bad_activity)
    if out["outcome"] != "genuine_error":
        raise AssertionError("incorrect activity fixture was not rejected")
    results["incorrect_activity"] = out
    malformed_clear = record(g, [fixed], F(1), False, "1")
    malformed_clear["clear"] = None
    if verify_trace(malformed_clear)["outcome"] != "genuine_error":
        raise AssertionError("clear=None schema fixture failed")
    results["clear_none"] = verify_trace(malformed_clear)
    malformed_g = record(g, [fixed], F(1), False, "1")
    malformed_g["g"] = None
    if verify_trace(malformed_g)["outcome"] != "genuine_error":
        raise AssertionError("bad g schema fixture failed")
    results["bad_g"] = verify_trace(malformed_g)
    h_a = (1, 1, 1, 1, 1, 52, 53)
    h_b = (1, 1, 1, 1, 1, 52, 54)
    swap_row = {"index": 1, "h": list(h_b), "g": list(map(str, h_b)), "groups": ["same"]}
    bind_errors = trace_binding_errors(swap_row, {1: h_a, 2: h_b}, {1: {"same"}, 2: {"same"}}, 1)
    if not bind_errors or "exact index" not in bind_errors[0]:
        raise AssertionError("swapped index/tuple fixture failed")
    results["swapped_index_tuple_same_groups"] = {"errors": bind_errors}
    shell_ok = [{"h4": 1}, {"h4": 2}, {"h4": 3}]
    missing_shell_errors = shell_manifest_errors(1, 3, shell_ok[:2], {})
    duplicate_shell_errors = shell_manifest_errors(1, 3, [shell_ok[0], shell_ok[1], shell_ok[1]], {})
    if not missing_shell_errors or not duplicate_shell_errors:
        raise AssertionError("missing/duplicated primary shell fixture failed")
    results["missing_primary_shell"] = {"errors": missing_shell_errors}
    results["duplicated_primary_shell"] = {"errors": duplicate_shell_errors}
    return results


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--study", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()
    if args.out.exists():
        raise FileExistsError(f"refusing to overwrite {args.out}")
    args.out.mkdir(parents=True)
    fixture_results = fixtures()
    datasets = [validate_dataset(args.study / "run_v1", "A", 1),
                validate_dataset(args.study / "run_v1", "C", 2)]
    report = {"status":"FINAL delivered, not accepted", "fixtures":fixture_results,
              "datasets":datasets, "limitations":[
                  "No new trajectories or tuple populations were generated.",
                  "The delivered primary rows were checked for uniqueness, exact per-shell family counts, box totals, empty-list and selection-group consistency; every selected trace is bound to the tuple at its own index.",
                  "All selected recorded trace steps were independently recomputed. Minimum clear-point witnesses were checked, but every clear-set length and component count was not independently recomputed.",
                  "The study bounds remain partial (A h4<=7; C h4<=9); requested larger shells remain unprocessed.",
                  "Study rows are numerical-envelope tuples and carry SavedBandClearPoint witnesses; they do not instantiate noBand-only survivor results or prove the universal survivor implication.",
                  "This verifier supports ARW item 1 only; it neither completes that item nor the broader AP/grid G1/G2 n=8 programme or the remaining domain, consumer-join, and assembly items."]}
    (args.out / "verifier_v3_results.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status":report["status"], "datasets":datasets, "fixture_count":len(fixture_results)}))


if __name__ == "__main__":
    main()
