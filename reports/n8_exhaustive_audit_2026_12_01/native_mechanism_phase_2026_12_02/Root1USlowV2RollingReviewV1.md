# U-to-V2 slow-reader selector review

Rules: 1, 7, 8, 9, 13, 15, 16, 18, 20, 22.

## Checked evidence

The accepted modules are:

- `Root1USlowV2RollingDec4V5.lean`, SHA-256 `7561b00e856c23c872015be1fda397ebb775db7da69b8e9372a1b45a543ea595`: exit 0, five theorem footprints, standard axioms only.
- `Root1USlowV2RollingDec4V12.lean`, SHA-256 `ad69285adc08abe105f6a76fb01bd0f6b22ffe95fbf6ddb56fa1792cdf7514f2`: exit 0, one theorem footprint, standard axioms only.
- `Root1USlowV2RollingDec4V13.lean`, SHA-256 `08b93e72327834a6062aaacf5bf10b32d4655105eeda20681e8c74f8e9b63ff3`: exit 0, one theorem footprint, standard axioms only.

V12 imports V5 and V13 composes V12 with the accepted actual U-entry theorem. Their check records bind the imported source/output hashes.

## Mathematical and boundary review

At (V2=9/g_2), the self-reading x2 lies exactly on the closed lap-1 clearance face. x1 is active only on the strict band (7g_2<9g_1<9g_2), and its actual next opening there is (9/g_1). Both equality faces are correctly assigned to clearance.

The x4 result uses the E guard (7g_5<9g_4), the actual U-entry face (65g_4\le15g_6), and x2's U activity (7g_6<65g_2); it places the x4 reading in the closed lap-2 clearance interval. The other readers clear by the previously checked slow-landing facts and the Root1 bounds. Thus V2 is fixed or has x1 as its unique active blocker; the move uses the actual next-opening witness, not a candidate substituted for the selector.

V12 supplies the actual U-to-V2 move when x1 is clear at U and x2 is active there. V13 derives the required E guard from `ue_U_entry` under the actual prefix hypotheses, so the composed result does not retain E as an unpaid premise. The physical-time scale is preserved: the displayed arguments are (R/8), and the comparison conditions use the corresponding scaled reading (R g_i).

## Scope

The checked result is a local actual continuation: under the stated U-entry and slow-reader conditions, U moves to V2, then V2 is fixed or moves to x1's actual opening. It does not discharge the subsequent x1 landing or close the other U branches. The `[PROVISIONAL: covering]` tag on the staged V5 result remains attached to its clearance claim; this review does not promote it to whole-family coverage.
