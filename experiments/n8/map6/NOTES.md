# map6 — the MECHANISM_MAP_v6 rebuild register (inherited from the Claude session b8e012b1, quota-dead)

Owner directive (2026-11-30): rebuild the description of what forces the cascade
(the D1-D7 clauses, from E282/E289/E290 + E606-E623), then read E624-E1020 against
it entry by entry; every future entry's Consequence line either changes the
description or says why not. The new map version (MECHANISM_MAP_v6) goes through
compile-diff before replacing v5.

State at inheritance: description_v1 drafted (D1-D7, audited CLEAN against
RULES_n8_v5.md); brief template audited CLEAN; the dead session launched its 10
readers but produced no TSVs before dying. THIS session re-launches the readers
(general-purpose agents, briefs verbatim from the dead session's brief_v1.md),
writing TSVs to this directory as reader_NN.tsv.

Numbering collision warning: the log contains BOTH sessions' entries — duplicate
numbers E877/E879/E880/E923/E924/E983/E988/E989/E991/E992/E995/E997 (ZCode vs
Claude sessions). The brief handles it (one row per ## E header, by log line).
Chunk 10's range starts at OUR E997 handoff entry; the Claude session's
E998-E1020 follow it to the log's end (line 24390).

After all 10 readers: fold the tables into description_v2 (revise where entries
contradict/sharpen), then build MECHANISM_MAP_v6 (the owner's frame in the
cascade's own objects), compile-diff it, promote.
