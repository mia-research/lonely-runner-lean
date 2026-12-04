# Full cascade partition of the saved [25,29) parent — 2 December 2026

Rules: 1, 7, 8, 13, 15, 18, 20, 22. Exact symbolic derivation over one existing parent only; no population, sweep, certificate generation, Lean, active-source edit, or SQL.

## Normalization and domain

The source's time variable is physical `t`; the saved exact diagnostic uses `R=8t`. Thus its bad-phase condition `|dR−8z|<1` is exactly `InWay d t`, and its opening `(8z+1)/d` is the scaled form of the source opening `(z+1/8)/d`. The first saved point's `9/x5` and `33/x6` are scaled R values; physical times are those numbers divided by 8.

Let the tuple be `(1,x1,x2,x3,x4,x5,x6)` in the closed parent

`P: x1,x2∈[2,3], x3∈[3,4], x4∈[5,6], x5∈[7,8], x6∈[25,26], x1≤x2`.

The other sorted inequalities follow from these bands. Ties at the parent faces are retained.

## Actual cascade, branch by branch

At `R=1`, `x1..x4` and `x6` are clear (for `x6`, the nearest multiple is 24 and `x6−24≥1`). `x5` is in the open bad interval around 8 exactly when `x5>7`. Hence `x5=7` is already terminal at R=1, while for `x5>7` the unique setter forces `E=9/x5`.

At E put `q4=9x4/x5` and `q6=9x6/x5`. The ranges are `45/8≤q4≤54/7` and `225/8≤q6≤234/7`. Therefore `x4` is blocked exactly when `q4>7`; `x6` is blocked exactly when `31<q6<33`. All of `x1,x2,x3,x5` are clear there. If `x4` is clear and `x6` is clear, E is terminal. If `x4` is clear and `x6` is blocked, the unique next opening is `F=33/x6`.

If `x4` is blocked at E, its opening is `A=9/x4`. If `x6` is also blocked, its competing opening is `33/x6`, but throughout P,

`3x6≥75>66≥11x4`,

so `9/x4>33/x6` strictly. Thus A is the unique latest opening; there is no tied-setter face on this parent. This corrects the infeasible face mentioned in v1, which is preserved unchanged. Moreover `x4>7x5/9≥49/9`, giving `9x3/x4≤324/49<7` and `10.5≤9x5/x4<81/7<15`. At A, `x3` and `x5` are therefore clear; `x1,x2` are also in `[1,7]`. Only the top reading can still block: `qA=9x6/x4` lies in `[75/2,234/5]`, and is bad exactly for `39<qA<41`. If it is clear, A is terminal. If it is blocked, `G=41/x6>A` is forced. At G, `x6G=41`, `x4G>9` (from `qA<41`) and `x4G≤246/25<15`, while `1·G`, `x1G,x2G,x3G` are in `[1,7]` and `x5G∈[287/26,328/25]⊂[9,15]`; G is terminal.

It remains the branch where `x4` was clear at E and `x6` blocked there, so F is forced. At F, `x1,x2,x3` and `x5` are clear, `x6F=33`, and `qF=33x4/x6∈[165/26,198/25]`. If `qF≤7`, F is terminal. If `qF>7`, then `H=9/x4>F` is forced by x4. At H, `x1,x2∈[3,27/5]`; from `qF>7` one has `x4>7x6/33≥175/33`, so `x3H<1188/175<7`. Also `10.5≤x5H<2376/175<15`. Thus only x6 may block at H. Set `qH=9x6/x4`. Since H>F, `qH>33`; and `x4>7x6/33` gives `qH<297/7<47`. It is blocked exactly when `39<qH<41`. If clear, H is terminal. If blocked, `G=41/x6>H` is forced. At G, `x6G=41`, `x4G>9` from `qH<41` and `x4G≤246/25<15`, `x1G,x2G,x3G≤164/25<7`, `1·G∈[1,7]`, and `x5G∈[287/26,328/25]⊂[9,15]`; G is terminal.

Consequently every point of this *one closed parent* reaches a terminal cascade point among `R=1,E,A,F,H,G`; every nonterminal transition above is the maximum of the actual blocked readings' next openings. The only terminal outcomes use a clear phase or the same latest-opening handover; no different mechanism appeared in this parent.

## Exact tie and boundary dispositions

- At R=1, `x5=7` is clear; `x5>7` forces E. The endpoint `x5=8` is in-way and still has opening `9/x5`.
- At E, `q4=7` and `q6∈{31,33}` are closed-clear faces. They are not blockers. `q4>7` and `31<q6<33` are strict blockers. If both block, A strictly outruns the top opening because `3x6>11x4`; equality is impossible on P.
- At A, `qA∈{39,41}` is clear; only strict interior `(39,41)` forces G.
- At F, `qF=7` is clear; `qF>7` forces H. At H, `qH∈{39,41}` is clear; only strict interior `(39,41)` forces G. G itself has its top exactly at the closed clearance face 41, and its x4 product strictly exceeds 9.
- All the displayed terminal inequalities include equality at closed clear faces. Parent-coordinate equalities are included wherever compatible with the strict blocked-phase conditions.

## Correction to the preserved v1 subregion

V1's condition `3x6≤11x4` was intended to include a tied or dominated x4 opening at E. It is impossible throughout P: `3x6≥75` and `11x4≤66`. More strongly, for its two-move terminal branch, its condition `33x4≤7x6` and `9x6<33x5` imply `9x4<7x5`, so x4 is automatically clear at E. The disjunction in v1 is redundant on the stated terminal region. This correction does not change the underlying two-move result for points satisfying the nonredundant conditions.

## Grade and remaining scope

This is an exact phase partition of the existing six-coordinate box, connected to the source's scaled openings; it is not Lean-checked and does not classify any other parent or repair the stored piece union. It establishes the feature (the ordered bands pin which phase each reading can occupy), the forcing (strict blocked intervals and the strict latest-opening comparisons above), and the common mechanism (successive latest openings). The old stored point lies in the `E→F` branch and is thereby accounted for together with the rest of this particular parent. No population-wide or G1/G2 exhaustiveness claim follows.

## Stable inputs

Hashes were checked before and after this derivation; they matched. Parent geometry and the saved witness are reused from the earlier exact audit; the 1,256 emitted-face inputs were not reread or rescanned here.

| Input | SHA-256 |
|---|---|
| `LonelyRunnerFresh/Fresh/Framework.lean` | `092893c31215d45d238c8231d9c0a5b67dcbc53a9b90e4ab8036a0c36acf5d33` |
| `LonelyRunnerFresh/Fresh/Cascade.lean` | `12651793fb4eb39c57641507fd874c94f32297fb8e5c9ea256a15a9ff8b2eb0f` |
| `LonelyRunnerFresh/Fresh/FastestCaptureRetention.lean` | `65e4c11dfed75927cc674604903e3555d4d979e5dca560cb6726e453ff0e7dc4` |
| `LonelyRunnerFresh/Fresh/NativeOneReaderDeformation.lean` | `d4a2fe528a093eba0976937b5065bbaff94d9b0b4fa17d0c6901ff82a5d83a0c` |
| `reports/n8_exhaustive_audit_2026_12_01/certificate_split_coverage_diagnostic.py` | `ab17326b0d7b3fd8f8d1549de8255c57a857802fc87980691b7fb35ac7c938be` |
| `reports/n8_exhaustive_audit_2026_12_01/certificate_split_coverage_diagnostic.json` | `603f1c717b72b2b106f236556aff1d46b4f4b843d9ed687da4d45c8d5b44cb55` |
| `experiments/n8/bandwin_2529_resisters_v1.json` | `23cc06640db3726e1d96bfffe760596997cb196f986a7ac491eba72a973b9040` |
