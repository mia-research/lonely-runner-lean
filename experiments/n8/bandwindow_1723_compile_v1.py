# bandwindow_1723_compile_v1.py -- compile driver for the [17,23) window-leaf
# tranche: ONE lean compile at a time (machine contended), verbatim recipe from
# the brief, axiom gate via m4fix_driver's axscan (exit 0 AND every '#print
# axioms' set a subset of {propext, Classical.choice, Quot.sound}; sorryAx
# anywhere = FAIL; wrapped bracket lists joined).  Results append to
# bandwindow_1723_results.tsv after every file.  usage:
#   python3 -I bandwindow_1723_compile_v1.py base|chunk N|grand|all [Nend]
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import m4fix_driver as md

FRESH = md.FRESH

FILES_BASE = ['BandWindow1723Data.lean']
FILES_CHUNKS = ['BandWindow1723_%d.lean' % c for c in range(20)]
FILES_GRAND = ['BandWindow1723Grand.lean']


def run_one(fname, LP):
    print('=== compiling %s ...' % fname, flush=True)
    ok, ct, cpu, note, nprints = md.compile_one(fname, LP, timeout=3000)
    line = '%s\t%s\t%.1f\t%.1f\t%s\n' % (fname, 'PASS' if ok else 'FAIL', ct,
                                         cpu, note)
    with open(os.path.join(HERE, 'bandwindow_1723_results.tsv'), 'a') as f:
        f.write(line)
    print('    %s' % line.strip(), flush=True)
    return ok


def main():
    mode = sys.argv[1]
    LP = md.lean_path()
    if mode == 'base':
        ok = run_one(FILES_BASE[0], LP)
        sys.exit(0 if ok else 1)
    if mode == 'chunk':
        c = int(sys.argv[2])
        ok = run_one('BandWindow1723_%d.lean' % c, LP)
        sys.exit(0 if ok else 1)
    if mode == 'grand':
        ok = run_one(FILES_GRAND[0], LP)
        sys.exit(0 if ok else 1)
    if mode == 'all':
        # base + chunks [start, end] + grand, one at a time
        c0 = int(sys.argv[2]) if len(sys.argv) > 2 else 0
        c1 = int(sys.argv[3]) if len(sys.argv) > 3 else 19
        withbase = '--nobase' not in sys.argv
        ok = True
        if withbase:
            ok = run_one(FILES_BASE[0], LP) and ok
        for c in range(c0, c1 + 1):
            ok = run_one('BandWindow1723_%d.lean' % c, LP) and ok
        ok = run_one(FILES_GRAND[0], LP) and ok
        sys.exit(0 if ok else 1)
    sys.exit('unknown mode (base|chunk N|grand|all)')


if __name__ == '__main__':
    main()
