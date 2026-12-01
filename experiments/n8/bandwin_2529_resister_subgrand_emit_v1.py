# bandwin_2529_resister_subgrand_emit_v1.py -- TWO-LEVEL sub-Grand emitter
# for the [25,29) RESISTER stratum: replaces the killed 141,111-piece
# monolith BandWin2529RGrand.lean (which stays on disk, uncompiled,
# untouched) with 11 sub-Grands + one top file, from the SAME data source
# (bandwin_2529_split_leaves_v1.json) as the v1 monolith emitter.
#
# New file; edits nothing existing.  THE TEMPLATE POINT: this architecture
# (chunks -> SUB_GRAND_CHUNKS-chunk sub-Grands -> one top file) is the
# designated pattern for the [41,43) d1 bulk (18,305 chunks); the two
# sizing constants below are the only knobs a next campaign needs to
# touch (everything else is derived from the data + the on-disk chunk
# set it reconstructs).
#
#   CHUNK_SIZE       = pieces per chunk file (must match the ALREADY
#                      EMITTED chunk set -- 128 here, the v1 emitter's CH)
#   SUB_GRAND_CHUNKS = chunks per sub-Grand (100 here -> 11 sub-Grands
#                      for 1,103 chunks: S = 0..9 own 100 chunks each,
#                      S = 10 owns the 103-chunk tail)
#
# Emitted files (Fresh/):
#   BandWin2529RSub_S.lean  (S = 0..10), namespace Fresh.BandWin2529RSub_S:
#     - imports its 100(103) chunk files, OPENS every one of them (the
#       v1 Grand's exact bug fix: gcovR mirrors reference the chunks'
#       wF0_R/wF1_R face names BARE, so every chunk namespace must be
#       opened in the file that mirrors it),
#     - set_option maxHeartbeats 10000000 (the sub disjunctions are
#       main-Grand sized, ~12.8k pieces each),
#     - per-chunk mirror defs gcovR_c (right-nested 128-piece
#       disjunction, identical shape to the monolith's, consumed by
#       `exact` up to delta -- the proven main-Grand discipline),
#     - abbrev subcov_S : the S-range's chunk-cover antecedent forms
#       disjoined (gcovR_a g \/ ... \/ gcovR_b g); abbrev = reducible so
#       `rcases` sees the Or through it,
#     - theorem subCover_S : subcov_S g -> Fresh.BandNoCarve.BandWindowType g
#       by the S-range-length rcases into the existing
#       Fresh.BandWin2529R_c.wchunk_R_c_total theorems,
#     - #print axioms subCover_S (gate: subset of the standard three).
#   BandWin2529RGrand2.lean, namespace Fresh.BandWin2529RGrand2:
#     - imports the 11 sub-Grands (+ data + BandCompBoxes), OPENS the 11
#       sub namespaces (subcov_S/subCover_S then resolve bare),
#     - abbrev subcovAll := subcov_0 g \/ ... \/ subcov_10 g,
#     - the three final theorems mirroring the old Grand's and the fixed
#       main Grand's shapes EXACTLY:
#         bandWin2529R_tranche       (h : subcovAll g) -> BandWindowType g,
#         bandWin2529R_tranche_noCarve -> Fresh.Certs.NoCarve g,
#         bandWin2529R_slot in the h2529 shape
#           (BandRange, BandSorted, 25 <= gs 6 /\ gs 6 < 29,
#            hrow : Fresh.BandNoCarve.BandCompBoxes.BulkRowCover gs \/ subcovAll gs)
#           -> Fresh.BandNoCarve.BandCompBoxes.BulkRowCover gs \/
#              Fresh.BandNoCarve.BandWindowType gs.
#
# NOTE on types: the task brief said BandCertData5T, but that name lives
# in the X24 thread only -- the on-disk truth (chunk theorems, the fixed
# main Grand BandWin2529Grand.lean, and the monolith) concludes
# Fresh.BandNoCarve.BandWindowType / Fresh.Certs.NoCarve / the
# Fresh.BandNoCarve.BandCompBoxes.BulkRowCover slot shape; that is what
# is mirrored here.  Likewise the chunk-cover theorem is
# wchunk_R{c}_total (its antecedent = the chunk's 128-piece face
# disjunction; the gcovR_c mirror is that antecedent form).
#
# usage: [probe|full]   (default: full;  probe = chunks 0..2 toy instance
# exercising every emitted pattern -- opens, abbrev-rcases, exact-delta,
# two-level subcovAll, NoCarve, slot -- for a fast spot gate before the
# ~2.5h/sub-Grand queue is committed).
import json, re, sys, time

N8 = '/Users/trentpalelei/Desktop/Math Ex/experiments/n8'
FRESH = '/Users/trentpalelei/Desktop/Math Ex/LonelyRunnerFresh/Fresh'
LEAVES_IN = N8 + '/bandwin_2529_split_leaves_v1.json'

# ---- TEMPLATE POINT: the two sizing knobs ----
CHUNK_SIZE = 128            # pieces per chunk file (matches the emitted set)
SUB_GRAND_CHUNKS = 100      # chunks per sub-Grand file


def faces_ok(pc):
    """Integer-exact mirror of the bandWindow_of_int hypotheses."""
    K, W, D, J = pc['K'], pc['W'], pc['D'], pc['J']
    xn, xd = pc['X']
    yn, yd = pc['Y']
    if D <= 0 or xd <= 0 or yd <= 0:
        return False
    if xd > xn or 7 * xd < xn:            # 1 <= X <= 7
        return False
    if xn * yd > yn * xd:                 # X <= Y
        return False
    if 7 * yd < yn:                       # Y <= 7
        return False
    if K[0] != D or W[0] != 0 or J[0] != 0:
        return False                      # rho_1 pinned
    for i in range(7):
        if K[i] < 0 or W[i] < 0:
            return False
        if (8 * J[i] + 1) * xd * D > xn * K[i]:              # hexit
            return False
        if yn * (K[i] + W[i]) > yd * D * (8 * J[i] + 7):     # hentry
            return False
    return True


def load_chunks():
    """Reconstruct the v1 emitter's deterministic chunk membership from the
    same json (same faces_ok mirror, same exact-key dedupe, same sort), then
    CROSS-VALIDATE against the on-disk chunk files (every chunk file's
    wK_R{ids} set must match the reconstruction -- the gcovR mirrors and the
    sub coverings are only as good as this match)."""
    leaves = json.load(open(LEAVES_IN))
    print('leaves in: %d' % len(leaves))
    bad = [i for i, p in enumerate(leaves) if not faces_ok(p)]
    assert not bad, 'failing leaves: %s' % bad[:10]
    print('all leaves pass the faces_ok mirror')
    seen = {}
    for p in leaves:
        seen.setdefault((p['D'], tuple(p['K']), tuple(p['W'])), p)
    pieces = sorted(seen.values(),
                    key=lambda p: (p['D'], tuple(p['K']), tuple(p['W'])))
    print('distinct (D, K, W): %d (dedupe removed %d)' % (len(pieces), len(leaves) - len(pieces)))
    for i, p in enumerate(pieces):
        p['id'] = i
    nch = (len(pieces) + CHUNK_SIZE - 1) // CHUNK_SIZE
    chunks = [pieces[c * CHUNK_SIZE:(c + 1) * CHUNK_SIZE] for c in range(nch)]
    print('reconstructed %d chunks of %d pieces' % (nch, CHUNK_SIZE))
    # cross-validate every chunk file's id set
    ndisk = 0
    for c in range(nch):
        src = open('%s/BandWin2529R_%d.lean' % (FRESH, c)).read()
        disk = sorted(int(m) for m in re.findall(r'def wK_R(\d+) :', src))
        mine = sorted(p['id'] for p in chunks[c])
        assert disk == mine, 'chunk %d mismatch: disk %d ids vs reconstruction %d ids' % (
            c, len(disk), len(mine))
        ndisk += 1
    print('cross-validated all %d on-disk chunk files against the reconstruction' % ndisk)
    return chunks


def disj(ids):
    terms = ['(∀ i, wF0_R%d i ≤ g i ∧ g i ≤ wF1_R%d i)' % (n, n) for n in ids]
    s = terms[-1]
    for t in reversed(terms[:-1]):
        s = '(%s ∨ %s)' % (t, s)
    return s


def orlist(terms):
    s = terms[-1]
    for t in reversed(terms[:-1]):
        s = '(%s ∨ %s)' % (t, s)
    return s


def emit_sub(S, chunks, nch, nsub):
    """Sub-Grand S: chunks [S*SUB_GRAND_CHUNKS, ...]; the LAST sub folds the
    remainder tail (hi = nch-1, e.g. S = 10 owns 1000..1102 = 103 chunks)."""
    lo = S * SUB_GRAND_CHUNKS
    hi_incl = (nch - 1) if S == nsub - 1 else min(lo + SUB_GRAND_CHUNKS - 1, nch - 1)
    cs = list(range(lo, hi_incl + 1))
    L = []
    L.append('import Fresh.BandWin2529Data')
    for c in cs:
        L.append('import Fresh.BandWin2529R_%d' % c)
    L.append('')
    L.append('/-!')
    L.append('# The [25,29) RESISTER sub-Grand %d of 11: chunks %d-%d' % (S, lo, hi_incl))
    L.append('(pieces %d-%d of %d), of the certified split-leaf piece set' % (
        chunks[lo][0]['id'], chunks[hi_incl][-1]['id'],
        sum(len(ch) for ch in chunks)))
    L.append('')
    L.append('Generated by `experiments/n8/bandwin_2529_resister_subgrand_emit_v1.py`')
    L.append('from `bandwin_2529_split_leaves_v1.json` (same source as the v1')
    L.append('monolith, which stays on disk uncompiled and untouched).  This is')
    L.append('level 1 of the two-level architecture: this file opens ALL of its')
    L.append('chunk namespaces (the gcovR mirrors reference the chunks\' bare')
    L.append('wF0_R/wF1_R face names -- the v1 monolith\'s exact bug, 1,103')
    L.append('missing opens), mirrors each chunk\'s inlined piece disjunction as')
    L.append('a `gcovR_c` def (consumed by `exact` up to delta, the main-Grand')
    L.append('discipline), disjoins its range\'s chunk-cover antecedent forms as')
    L.append('`subcov_%d`, and proves `subCover_%d : subcov_%d g →' % (S, S, S))
    L.append('Fresh.BandNoCarve.BandWindowType g` by the %d-case rcases into the' % len(cs))
    L.append('existing chunk totalities.  Independent of every other sub-Grand:')
    L.append('a failure here is diagnosed and recompiled in isolation.  The top')
    L.append('file `Fresh.BandWin2529RGrand2.lean` disjoins the 11 `subcov_S` and')
    L.append('mirrors the old Grand\'s three theorems.  Nothing existing is')
    L.append('edited.')
    L.append('')
    L.append('COVERING STATUS (rule 7(b)): every theorem here is an implication')
    L.append('over the recorded pieces\' faces; the pieces cover their data-side')
    L.append('share of the 75,897 resister boxes of the [25,29) R0<1 stratum')
    L.append('[PROVISIONAL: covering].')
    L.append('-/')
    L.append('')
    L.append('namespace Fresh.BandWin2529RSub_%d' % S)
    L.append('')
    for c in cs:
        L.append('open Fresh.BandWin2529R_%d' % c)
    L.append('')
    L.append('set_option maxHeartbeats 10000000')
    L.append('')
    for c in cs:
        ids = [p['id'] for p in chunks[c]]
        L.append('/-- Mirror of chunk %d\'s inlined piece disjunction' % c)
        L.append('(the chunk-cover antecedent form of')
        L.append('`Fresh.BandWin2529R_%d.wchunk_R%d_total`). -/' % (c, c))
        L.append('def gcovR_%d (g : Fin 7 → ℝ) : Prop := %s' % (c, disj(ids)))
        L.append('')
    L.append('/-- The sub-Grand %d covering: its %d chunks\' antecedent forms,' % (S, len(cs)))
    L.append('disjoined (`abbrev` = reducible so `rcases` sees the Or through it). -/')
    L.append('abbrev subcov_%d (g : Fin 7 → ℝ) : Prop := %s' % (
        S, orlist(['gcovR_%d g' % c for c in cs])))
    L.append('')
    L.append('/-- **The sub-Grand %d theorem**: a tuple in some recorded piece\'s' % S)
    L.append('box of chunks %d-%d carries a `WindowCert`, hence is' % (lo, hi_incl))
    L.append('`BandWindowType`. -/')
    L.append('theorem subCover_%d (g : Fin 7 → ℝ)' % S)
    L.append('    (h : subcov_%d g) :' % S)
    L.append('    Fresh.BandNoCarve.BandWindowType g := by')
    L.append('  rcases h with %s' % (' | '.join('h%d' % i for i in range(len(cs)))))
    for i, c in enumerate(cs):
        L.append('  · exact Fresh.BandWin2529R_%d.wchunk_R%d_total g h%d' % (c, c, i))
    L.append('')
    L.append('#print axioms subCover_%d' % S)
    L.append('')
    L.append('end Fresh.BandWin2529RSub_%d' % S)
    open('%s/BandWin2529RSub_%d.lean' % (FRESH, S), 'w').write('\n'.join(L) + '\n')
    return lo, hi_incl, len(cs)


def emit_top(ranges, nsub):
    """Top file: imports the 11 sub-Grands, subcovAll, the three final
    theorems in the fixed main Grand's exact shapes."""
    T = []
    T.append('import Fresh.BandWin2529Data')
    T.append('import Fresh.BandCompBoxes')
    T.append('import Fresh.BandComp')
    for S in range(nsub):
        T.append('import Fresh.BandWin2529RSub_%d' % S)
    T.append('')
    T.append('/-!')
    T.append('# The [25,29) schema-2 RESISTER tranche totality, TWO-LEVEL (the')
    T.append('# h2529 slot\'s window-type half, resister stratum)')
    T.append('')
    T.append('Generated by `experiments/n8/bandwin_2529_resister_subgrand_emit_v1.py`')
    T.append('(the two-level replacement for the killed 141,111-piece monolith')
    T.append('`BandWin2529RGrand.lean`, which stays on disk uncompiled and')
    T.append('untouched).  Level 2: `subcovAll` disjoins the 11 sub-Grands\'')
    T.append('`subcov_S` coverings, and the three final theorems mirror the old')
    T.append('Grand\'s -- and the fixed main Grand\'s (`Fresh.BandWin2529Grand`) --')
    T.append('shapes exactly, by rcases over `subcovAll` into the')
    T.append('`subCover_S` theorems.  The sub-Grands are independent: any single')
    T.append('failure blocks only its own file, not the tranche.')
    T.append('')
    T.append('COVERING STATUS (rule 7(b)): every theorem here is an implication')
    T.append('over the recorded pieces\' faces.  The data-side facts: the pieces')
    T.append('cover ALL 75,897 resister boxes of the [25,29) R0<1 stratum (the D=1')
    T.append('boxes with no constant-form window cert; solved by')
    T.append('`bandwin_2529_split_v1.py`, every piece re-verified integer-exact at')
    T.append('generation), and every piece\'s certificate satisfies the seven')
    T.append('`WindowCert` face conditions.  Together with the main stratum\'s')
    T.append('`Fresh.BandWin2529Grand` (its 19,534 pieces over the 395,632')
    T.append('directly-certified roots), the two tranches\' coverings partition')
    T.append('the certified R0<1 stratum\'s obligation of the h2529 slot; the')
    T.append('band-wide ∀gs covering stays data-side [PROVISIONAL: covering].')
    T.append('Nothing existing is edited.')
    T.append('-/')
    T.append('')
    T.append('namespace Fresh.BandWin2529RGrand2')
    T.append('')
    for S in range(nsub):
        T.append('open Fresh.BandWin2529RSub_%d' % S)
    T.append('')
    T.append('set_option maxHeartbeats 10000000')
    T.append('')
    T.append('/-- The all-sub covering: the 11 sub-Grands\' coverings, disjoined')
    T.append('(`abbrev` = reducible so `rcases` sees the Or through it). -/')
    T.append('abbrev subcovAll (g : Fin 7 → ℝ) : Prop := %s' % (
        orlist(['subcov_%d g' % S for S in range(nsub)])))
    T.append('')
    T.append('/-- **The resister tranche theorem**: a tuple in some recorded')
    T.append('piece\'s box carries a `WindowCert`, hence is `BandWindowType`. -/')
    T.append('theorem bandWin2529R_tranche (g : Fin 7 → ℝ)')
    T.append('    (h : subcovAll g) :')
    T.append('    Fresh.BandNoCarve.BandWindowType g := by')
    T.append('  rcases h with %s' % (' | '.join('h%d' % S for S in range(nsub))))
    for S in range(nsub):
        T.append('  · exact subCover_%d g h%d' % (S, S))
    T.append('')
    T.append('/-- The `NoCarve` form (`windowCert_noCarve`). -/')
    T.append('theorem bandWin2529R_tranche_noCarve (g : Fin 7 → ℝ)')
    T.append('    (h : subcovAll g) :')
    T.append('    Fresh.Certs.NoCarve g := by')
    T.append('  obtain ⟨c, hbox⟩ := bandWin2529R_tranche g h')
    T.append('  exact Fresh.Certs.windowCert_noCarve c g hbox')
    T.append('')
    T.append('/-- **The h2529-slot-shaped theorem** for the resister stratum (the')
    T.append('slot\'s window-type half, resister covering): at a sorted band tuple,')
    T.append('the landed schema-1 bulk covering OR this tranche\'s recorded-piece')
    T.append('covering gives the slot\'s conclusion.  The full slot composes this')
    T.append('with `Fresh.BandWin2529Grand.bandWin2529_slot` (the main stratum\'s')
    T.append('half): the two window coverings are disjoint in their data-side')
    T.append('obligations and their theorems are independent. -/')
    T.append('theorem bandWin2529R_slot (gs : Fin 7 → ℝ)')
    T.append('    (_hr : Fresh.BandNoCarve.BandRange gs)')
    T.append('    (_hso : Fresh.BandNoCarve.BandSorted gs)')
    T.append('    (_hband : 25 ≤ gs 6 ∧ gs 6 < 29)')
    T.append('    (hrow : Fresh.BandNoCarve.BandCompBoxes.BulkRowCover gs ∨')
    T.append('      subcovAll gs) :')
    T.append('    Fresh.BandNoCarve.BandCompBoxes.BulkRowCover gs ∨')
    T.append('      Fresh.BandNoCarve.BandWindowType gs := by')
    T.append('  rcases hrow with hr | hw')
    T.append('  · exact Or.inl hr')
    T.append('  · exact Or.inr (bandWin2529R_tranche gs hw)')
    T.append('')
    T.append('#print axioms bandWin2529R_tranche')
    T.append('#print axioms bandWin2529R_tranche_noCarve')
    T.append('#print axioms bandWin2529R_slot')
    T.append('')
    T.append('end Fresh.BandWin2529RGrand2')
    open(FRESH + '/BandWin2529RGrand2.lean', 'w').write('\n'.join(T) + '\n')


def emit_probe(chunks):
    """Toy instance over chunks 0-2 exercising EVERY pattern the real files
    use: bare face names under opens, gcovR mirrors, abbrev subcov (rcases
    through it), exact-delta into chunk totalities, two-level subcovAll of
    subcov abbrevs, obtain through BandWindowType, windowCert_noCarve, and
    the BulkRowCover slot shape.  Deleted again after it gates."""
    cs = [0, 1, 2]
    L = []
    L.append('import Fresh.BandWin2529Data')
    L.append('import Fresh.BandCompBoxes')
    L.append('import Fresh.BandComp')
    for c in cs:
        L.append('import Fresh.BandWin2529R_%d' % c)
    L.append('')
    L.append('/-!')
    L.append('# SPOT GATE for the two-level sub-Grand emission (probe over')
    L.append('# chunks 0-2).  Exercises every pattern of')
    L.append('# BandWin2529RSub_S.lean / BandWin2529RGrand2.lean at toy scale.')
    L.append('# Deleted after it gates.')
    L.append('-/')
    L.append('')
    L.append('namespace Fresh.BandWin2529RSub_probe')
    L.append('')
    for c in cs:
        L.append('open Fresh.BandWin2529R_%d' % c)
    L.append('')
    L.append('set_option maxHeartbeats 10000000')
    L.append('')
    for c in cs:
        ids = [p['id'] for p in chunks[c]]
        L.append('/-- Mirror of chunk %d\'s inlined piece disjunction' % c)
        L.append('(the chunk-cover antecedent form of')
        L.append('`Fresh.BandWin2529R_%d.wchunk_R%d_total`). -/' % (c, c))
        L.append('def gcovR_%d (g : Fin 7 → ℝ) : Prop := %s' % (c, disj(ids)))
        L.append('')
    L.append('abbrev subcov_probe (g : Fin 7 → ℝ) : Prop := %s' % (
        orlist(['gcovR_%d g' % c for c in cs])))
    L.append('')
    L.append('theorem subCover_probe (g : Fin 7 → ℝ)')
    L.append('    (h : subcov_probe g) :')
    L.append('    Fresh.BandNoCarve.BandWindowType g := by')
    L.append('  rcases h with %s' % (' | '.join('h%d' % i for i in range(len(cs)))))
    for i, c in enumerate(cs):
        L.append('  · exact Fresh.BandWin2529R_%d.wchunk_R%d_total g h%d' % (c, c, i))
    L.append('')
    L.append('/-- level-2 shapes -/')
    L.append('abbrev subcov_probe_b (g : Fin 7 → ℝ) : Prop := gcovR_1 g ∨ gcovR_2 g')
    L.append('')
    L.append('abbrev subcovAll_probe (g : Fin 7 → ℝ) : Prop :=')
    L.append('  subcov_probe g ∨ subcov_probe_b g')
    L.append('')
    L.append('theorem tranche_probe (g : Fin 7 → ℝ)')
    L.append('    (h : subcovAll_probe g) :')
    L.append('    Fresh.BandNoCarve.BandWindowType g := by')
    L.append('  rcases h with h0 | h1')
    L.append('  · exact subCover_probe g h0')
    L.append('  · rcases h1 with h1 | h2')
    L.append('    · exact Fresh.BandWin2529R_1.wchunk_R1_total g h1')
    L.append('    · exact Fresh.BandWin2529R_2.wchunk_R2_total g h2')
    L.append('')
    L.append('theorem noCarve_probe (g : Fin 7 → ℝ)')
    L.append('    (h : subcovAll_probe g) :')
    L.append('    Fresh.Certs.NoCarve g := by')
    L.append('  obtain ⟨c, hbox⟩ := tranche_probe g h')
    L.append('  exact Fresh.Certs.windowCert_noCarve c g hbox')
    L.append('')
    L.append('theorem slot_probe (gs : Fin 7 → ℝ)')
    L.append('    (_hr : Fresh.BandNoCarve.BandRange gs)')
    L.append('    (_hso : Fresh.BandNoCarve.BandSorted gs)')
    L.append('    (_hband : 25 ≤ gs 6 ∧ gs 6 < 29)')
    L.append('    (hrow : Fresh.BandNoCarve.BandCompBoxes.BulkRowCover gs ∨')
    L.append('      subcovAll_probe gs) :')
    L.append('    Fresh.BandNoCarve.BandCompBoxes.BulkRowCover gs ∨')
    L.append('      Fresh.BandNoCarve.BandWindowType gs := by')
    L.append('  rcases hrow with hr | hw')
    L.append('  · exact Or.inl hr')
    L.append('  · exact Or.inr (tranche_probe gs hw)')
    L.append('')
    L.append('#print axioms subCover_probe')
    L.append('#print axioms tranche_probe')
    L.append('#print axioms noCarve_probe')
    L.append('#print axioms slot_probe')
    L.append('')
    L.append('end Fresh.BandWin2529RSub_probe')
    open(FRESH + '/BandWin2529RSub_probe.lean', 'w').write('\n'.join(L) + '\n')
    print('wrote probe (chunks 0-2)')


def main():
    t0 = time.time()
    mode = sys.argv[1] if len(sys.argv) > 1 else 'full'
    chunks = load_chunks()
    nch = len(chunks)
    if mode == 'probe':
        emit_probe(chunks)
    else:
        # 11 sub-Grands for 1,103 chunks: the remainder chunk tail is FOLDED
        # into the last sub-Grand (task spec: S = 10 owns chunks 1000..1102,
        # i.e. 103 chunks), never emitted as its own tiny file.
        nsub = max(1, nch // SUB_GRAND_CHUNKS)
        ranges = []
        for S in range(nsub):
            lo, hi, n = emit_sub(S, chunks, nch, nsub)
            ranges.append((lo, hi))
            print('wrote BandWin2529RSub_%d.lean (chunks %d-%d, %d chunks)' % (S, lo, hi, n))
        emit_top(ranges, nsub)
        print('wrote BandWin2529RGrand2.lean (11 sub-Grands)')
    print('%.1f s' % (time.time() - t0))


if __name__ == '__main__':
    main()
