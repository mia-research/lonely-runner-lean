# description_v2 — what forces the cascade (n8, order eight)

Folded from `reader_01.tsv` … `reader_10.tsv` (413 rows, E624–E1020; the two
sessions' duplicate numbers are disambiguated by @line where cited) against
description_v1 (D1–D7, from E282/E289/E290 + E606–E623; provenance in
`NOTES.md`). Discipline of the fold: a clause changes only where a table row
sharpens or extends it; every grade tag is carried exactly as the readers
tagged it ([L] in Lean, [P] derivation, [OBS] observed, [T] tested exact,
[PROVISIONAL: covering] / [PROVISIONAL: counting tool] as tagged, PARTIAL
scopes and steer (float LP) recorded where they bind); withdrawals are recorded
where they land; nothing becomes proved by being repeated. Grep of the ten
tables for "contradicts": 0 rows. The tables correct themselves through named
withdrawal/correction entries; the load-bearing ones are recorded in the
clauses below.

---

## D1 (the AP/grid; proved)

The AP, and any primitive integer arrangement whose speeds form a complete
residue system mod 8, is lonely for every runner at the class-1 instant, laps
invisible (the $\varphi(8)$ law). In R units: at $R = 1$ every reading lies at
distance at least 1 from every multiple of 8. Unchanged and [L].

Sharpened. The law now has a coordinate form that holds for every arrangement:
a subject is lonely at $t$ exactly when every reading is AP/grid-ok at scale
$1/(8t)$, injective or not (`lonelyAt_iff_view`, E741 [L]), and for admissible
arrangements that view exists and is unique (E739 [L]). At the AP's own first
instant $1/(8m)$ a reading is clear iff its residue status at scale $m$ is ok —
residues 2–6 always, 1 with non-negative deviation, 7 with non-positive
deviation, never 0 (`clear_at_bound_iff`, E740 [L]); at $t = 1/8$ integer
speeds matter only mod 8 (`isolatedAt_eighth_mod8`, E785 [L]). The half-step
lemma: at $t = (2n+1)/(2s)$ an AP block of step $s$ shows the phases $xt$ and
$xt + 1/2$ only, so both clear gives every one clear ([L] as a type; the
interleaved reading is reasoned, not checked — E649). The class-1 instants of a
frozen reading $d$ read the other readings as rotations by their deviations on
the grid through $d$ (E747/E748 [L]); for whole readings $M$ is bad for $f$
iff (A) $f < d$ and $d \mid fM$, or (B) $f > 8-d$ and $fM \equiv -1 \pmod d$;
the residue $M \equiv -7^{-1} \pmod d$ is bad for 7 and for no other reading,
so every conflict contains 7; over all 127 frozen sets the conflicts are 30,
all at $d = 2, 4, 6$ (E749 [P; exact check; conflict test PROVISIONAL:
covering]).

## D2 (an arrangement is a deviation)

Any arrangement is the AP/grid plus a deviation. A deviation does not destroy a
runner's isolation; it moves it from the global instant to a local event. What
is to be shown is that this displacement is forced.

Sharpened. The first sentence is now a theorem of record for admissible
arrangements: every admissible arrangement is, uniquely, the AP/grid through
its least reading plus a deviation of at most half a step per reading
(`every_arrangement_viewed`, axiom-clean, E739 [L]), and every cascade move
takes the view at scale $D$ to the view at $dx/(8N+1)$, so the cascade is a
sequence of AP/grid views (`move_view`, E742 [L]). "Does not destroy" is
quantitative: for every ordered arrangement of positive real speeds and every
subject whose baseline has an early lonely component of positive width, the
isolation persists for all arrangements in a neighbourhood and is carried by
the least largest exit of the alive baseline exits (E626 [L, resting on the
PROVISIONAL covering step `cover_general`]); grids near an isolated $w$, taken
on the inner side of each touch, are isolated at $w$'s own instant (E772 [L]).
Some deviations are forced to be genuine: $(1,\dots,7,9)$ is not within $d/8$
of any grid [L], and an arrangement is near a grid exactly when no two speeds
are congruent mod 8 (E775 [L]; E774's (B) stays OWED). The frame itself was
re-confirmed by withdrawal: an entry treating existence as open was withdrawn
in full — existence is proved at the AP/grid and the displacement is what is to
be shown (E923@19680 withdrawn by E924@19697 [confirms]). The owning question
has two parts: locating, from the move rule ([P; L `clearFirst_zone_form`]),
and that the displaced isolation is there to be located — rule 1's
displacement, with C14, the mover ladder and the rule 4 step as its pieces
([PARTIAL: the record as read]; E1011 [confirms]). The displacement is regular
where tested: at the landing every deviation holds its frozen six's cell, from
the cell's left end unless it is the last setter, which holds it by its own
exit; cell length plays no part, so the earlier long-cell account was a
sufficient condition in place of the mechanism (E736); on the residual members
tested every cascade move is a fast reading's exit blocked by a fast reading,
the slow reading never in the way, and with the slow reading as the deviation
the landing is the fast six's first $1/8$-lonely instant after $1/8$ (E725 [P
item 3; OBS exact; PARTIAL]; E732 for the third member); in three populations
every G1-to-G6 geometry has its six fast readings lonely in the slow reading's
first clear arc, cascade landing there, reason not understood (E735 [OBS
exact; P]). The landing reads in grid words: at the landing the arrangement is
the grid of step $g = 4s/(8j+1)$ plus a deviation of at most $3g/4$ per
reading, with the last setter on the box boundary (E738 [P; owner correction
recorded that "no arrangement escapes" is not the conjecture]).

## D3 (the cascade follows the displacement; definition, tested)

Start at $R = 1$. A reading is in the way at $R$ when $R\,r$ lies within 1 of a
multiple of 8. The cascade moves to the largest exit among the readings in the
way and lands at the first $R$ where none is in the way. The landing is the
least $R \ge 1$ with no reading in the way, and it is a lonely instant.
Definition unchanged.

Sharpened. The pointer chain is a Lean object: the next instant is a function
of the current one, every move lands on a zone exit, laps never decrease, and
the lap-free state is the offset vector (`isMove_exit`, E786 [L; OBS exact,
52,000/52,000]). For any arrangement the landing is the least class-1 instant
at which every reading is good in that instant's own view
(`isFirst_iff_least_goodM`, E754 [L]); every move of a carried chain lands on
the setter's class-1 instant with the setter at exactly $1/8$ (E757 [L]). In
the generic bulk the exact cascade lands at $R^* < 2$ almost always and a short
list of fixed instants — $R = 1$ and the first-lap values $8/7, 4/3, 16/11,
8/5, 16/9$ — covers the sample (E636 [L and OBS]). The cascade is the walk from
$t = 0$ across the overlapping open zones that contain 0, using the least
number of zones, landing at their far end (E682 [P]); at a fixed arrangement no
other landing is possible — every walk through the zones that stops, stops at
the cascade's landing (E683 [P]); every chain obeying the overlap condition
($a+b > 8|mb-na|$ on neighbours) and the apart condition ($a+b \le 8(ka-mb)$
two apart) lands at the cascade's landing, and what picks out the walk is the
latest-exit choice itself (E689, E694, E695 [P]). Along an AP block the step
rule is a theorem for all real speeds: which block-mate is in the way and when
each one exits are functions of $\mathrm{fract}(\sigma(i-j)\,s\,t)$ and the
side of the subject, nothing using integrality (E660 [L], from E658/E659's
140,597 moves with 0 differences [P for the derivation; OBS exact]). The
wall-window split: for a slow set $S$ and fast readings $F$, the landing is
$F$'s cascade started at the opening of one of $S$'s windows (E929 [P; OBS for
the three-end form; PARTIAL]); the Lean core is `Fresh/WallWindowLaw.lean`,
axiom-clean, and deliberately contains no termination step, no covering step,
no $9/7$ move-ratio part, no multi-move word and no existence step (E934 [L]).
For $(1,\dots,7,X)$ every subject lands at one of three closed-form instants,
the same for the 29 short gaps as for every other $X$ (E777 [P; OBS exact,
1,544/1,544]); for $(1,\dots,6,X,Y)$ the landing is derived for every subject,
the cascade of one group of readings inside the window of the other (E779–E781
[P; regime 1 PROVISIONAL: covering; OBS exact]), and the isolation of all eight
runners is in Lean for all naturals $7 \le X < Y$ (`family_isolation`, E782
[L; PROVISIONAL: covering at `exists_clear_in`; owner ruling E783 keeps the
covering tag on everything resting on it]). The cascade follows the AP's own
chain of isolation $1 \to 9/7 \to 3/2 \to 9/5 \to 9/4 \to 17/7 \to 3$ until the
first stop where one ratio of the arrangement has passed its threshold, and
leaves it there (47,458/47,458; E963 [T exact; PARTIAL populations]); finite
arrival: the cascade reaches the first clear point at or beyond its start
whenever one exists (`Cascade.exists_fixed_of_lonely`,
`fixed_is_first_clear_from`, E857 [L/T]).

## D4 (only the neighbours bind)

Isolation needs only the two neighbours at distance at least $1/8$; the others
lie anywhere in the other $6/8$. A runner matters only by entering the arc, and
then it is a neighbour (the hand-off). At first order each runner's first
isolation depends on its own deviation and its neighbours'.

Sharpened, now partly [L]. In an ordered arrangement only the subject's
neighbours and the two ends are tied by the ratio condition; every other runner
may move anywhere that keeps the order and the subject stays isolated
(`neighbourEnds_isolation`; `ap_middle_free`, E765 [L]; the speed-$1/8$
end-subject theorems stay [OWED: compile]). The cascade reads only the speeds
of the readings in the way at the instants it visits: reading sets agreeing
there have the same moves from $t$; on E325's rows 261,898 of 364,000 reading
slots are never read (E787 [L; OBS exact]). The class at an isolation is the
ordered neighbour pair, at most 42 per subject (E784 [P]); the landing always
has the ahead track neighbour at its edge $+1/8$, set by the cascade's last
move and forced (E680 [P; OBS]; E669's setter-at-$1/8$ reading), and E426's
form read as the clear window holds at every landing, with the ahead neighbour
at the window's start and the behind neighbour at its end (E681 [P; OBS]). The
holes of the mechanism map are exactly the arrangements whose subject's two
neighbours do not lie in one AP block, so the landing comes from windows of
different blocks, or of no block, meeting (E667 [synthesis]); there the meeting
of windows is additive in the gap phases — the subject is isolated at $t$ iff
every partial sum, to the left and to the right, lies in $[1/8, 7/8]$ (E668 [P
for the sum form; reasoned for the place]), and the setter sits at speed
distance 2 or more, the slow-window-and-fast-exit structure seen without scale
separation, whether that names the landing untested (E669 [OBS exact;
PARTIAL]). On E340's crossers, holding each reading between its neighbours:
some reading can be moved anywhere between its two neighbours, the other six
frozen, without moving the landing out of the arc it is in (E940 [P per member,
PROVISIONAL: covering; OBS over the population]).

## D5 (first-order landing law)

For small deviations each lonely component of the subject's baseline lonely set
becomes [largest exit, smallest entry] of the readings bounding it. The landing
is the largest exit of the first alive component. Sharpened and extended.

- The grid certificates complete: every grid subject in [1..16] now has a Lean
  certificate of its first isolation at its radius, carried by the pair law as
  for the AP end runner (E624 [OBS and L]; v1 recorded 1,008 of 1,024). Every
  residual subject of a residual configuration has a first isolation certified
  in Lean at its radius, equal to the largest exit of its first alive
  component; the landing rule's radius for a subject is a finite minimum of
  linear thresholds, reproducing the five observed group radii exactly (E625
  [L, P, OBS]; 23,802 certificates banked, checking running).
- The local obligation is discharged under the finite ordering condition LDC,
  which holds for a baseline with a positive-width early exit and for the
  AP-type pair; what is left of the path statement is the uniform bound on the
  landing time, not a local statement (E627 [L]); the probe boxes are certified
  in full, so the landing rule, the pair law and the three tight reading sets
  rest on Lean statements for every baseline in the boxes (E629 [L]).
- First-order survival has a named Lean law: on E771's grid paths the
  relocation limit is the first lonely instant of $w$ at or after $T(w)$ whose
  piece survives the deformation, and survival holds iff $\delta_e/d_e \le
  \delta_o/d_o$ for every opener $o$ and entry $e$ (`TouchTheory.fo_iff`, E795
  [L]; it reproduces E772's exact limit in 360/360 [OBS exact]).
- Speed radii, ordered arrangements: with the subject, its neighbours and the
  two ends at their AP speeds, $1/12$ isolates all eight and $1/8$ isolates
  subjects 1–6; the end subjects between $1/12$ and $1/8$ are the open piece
  (E765 [L; [OWED: compile] for the $1/8$ theorems]).
- The covering steps stay [PROVISIONAL: covering]; the settled subjects of the
  residual configurations, the closed form of the radii, and a radius that does
  not depend on the baseline stay open (E624–E627 open columns).

## D6 (beyond first order: walls)

The first-order law fails first at a wall — a tie of two zone edges (often a
pinch birthing a new component), at a deviation set by the AP near-miss and the
two readings. Past the walls the path is a function of the walls' sign pattern
on the grids tested. Sharpened.

- Near the AP the relocation law is a finite list of pair walls set by the
  cascade's own step rule: 217 walls at relative $1/8$, 424 at $1/4$, all 217
  kept; every wall compares two runners' lap edges, $x_j/x_i$ against $(8a \pm
  1)/(8b \pm 1)$; the AP sits on exactly $x_7 = 7x_1$ and $3x_5 = 5x_3$ (E767
  [L by the definitions; OBS exact; PROVISIONAL: covering on the coverage
  claim, which is a restatement of what is owed]).
- The kinds are a fixed finite set, filled early: no new kind of wall between
  relative $1/8$ and $1/4$ — all 63 kinds (21 runner pairs by 3 edge types) are
  present at $1/8$ for the end subject and by relative $1/3$ for subjects 1, 6,
  2 and 5 — and what grows is the lap at which the edges meet, from at most 6
  to at most 10, not the kind (E768–E770 [OBS exact; PARTIAL per subject]);
  the 23 walls of the ratio-class boundary are derived and checked (E770).
- Class changes only at a pinch at the landing or the window's left end
  changing hands (E802 [P; OBS exact; two steps PROVISIONAL: covering]); the
  seam planes of the $h_3$ pinch family are weight cycles of product 1, and
  $h_3$ is the exit-exit equality, the tangency case (E838 [P; the five
  reductions conjecture-graded]).
- Short windows are walls nearly tying: each of E340's 21,102 short windows is
  the gap between a slower reading's zone exit and another's entry, which
  nearly coincide, and the path does not force the window to be short — under
  jitter that keeps the path it lengthens tenfold in 18,851 of 19,577 (E943
  [OBS exact; PARTIAL]); the 7 remainder are forced by one ratio $r_y/r_x =
  5/3$ making two zone-edge coincidences at once, and moving off it changes the
  path but not the landing (E944 [OBS exact]). Non-terminating fixed-instant
  checks come from BLOCKED points — reading vectors whose clear instants are
  isolated points that no dyadic cell around them can share — made by
  near-coincident 3-cycles of closing ratios (E936 [P with exact checks; OBS
  exact]).
- The tuple-level width route is the correct landing for corner-width
  certificates; the per-class uniform width version is false as stated (E982
  [L; T exact]).
- The past-walls sign-pattern claim of v1 stands as recorded; no table row
  extends or retracts it.

## D7 (open)

That the displacement is forced for every deviation, of any size — the uniform
statement (WindowBound OWED; LonelyRunnerAt8). Stays open. What changed is the
shape of the route around it:

- One-premise reductions of record: the route is one theorem with one owed
  premise, link 4 on AdmissibleRUp, and `remainder_iff` shows that premise is
  equivalent to LonelyRunnerEight (E763 [L]); in whole-number form,
  NatLonely8 → LonelyRunnerEight, a reduction of the real target, not a
  narrowing (E764 [L modulo the named premise]). What is owed there, as in
  E431, is a symbolic displacement statement beyond $1/16$ for several runners
  deviating together.
- An equivalence web: LonelyRunnerEight iff LeftClosed along every admissible
  grid-start path, for every subject; each approximating grid needs an
  isolation at a bounded instant and bounded instants suffice; bounded
  relocation is equivalent to the isolation of $w$ and needs no relocation
  (E771/E772 [L]). The route has one owed statement, the deformation for every
  admissible $w$ (E773 [confirms]).
- The band/tail reduction: `lonelyRunnerEight_of_band_tail6` :
  BandCertData6 → TailBelow17 → LonelyRunnerEight, with the two zone premises
  (`m4BoxNoCarvePinned_proved`, `chainBoxSoundPinned_proved`) already theorems
  (E925 [confirms the assembly and that the displacement derivation is NOT
  made there and stays OWED]; E983@22882 [L]; E997@23399 [confirms]). At the
  handoff the OWED set is exactly {BandCertData6, TailBelow17}, and both
  premises' skeletons are landed (`TailDispatchSlots` /
  `tailAbove51_of_dispatch`, E997-AMEND-2 [L]).
- Finiteness (G2) reduces exactly to the bound on $R^*$: outcomes named by $S$
  are finitely many for arrangements with $R^* = 8\,d_{\min}T \le B$ for every
  $B$, and an unbounded $R^*$ gives infinitely many; the fast readings' laps
  never enter (E938 [P; OBS exact]).
- Owner rulings of record: a covering tag stays and propagates to every result
  resting on it (E783); E750–E753 are withdrawn as a route, their class-1-view
  statements staying true (E754); the in-piece question is an equivalent form,
  not a reduction (E759); the window in NStarK must come from where the cascade
  lands — NStarK 6 and NStarK 7 stay OWED until then and the separate-window
  line (E987/E988) is paused (E1000).

---

## D8 (new) — phase windows and the quarter-lap arithmetic

Along an AP block the cascade's move is controlled by the block's phase step
$\delta = s\,t$ at the current exit: the predicted next setter (block, reading,
exit) equals the cascade's in 109,273 of 109,275 moves (E653 [derived and
OBS]). The block has explicit phase windows $C_j(q)$; following $\delta$
returns to the E326 pointer chain, so the line adds the windows and nothing
about which window the cascade reaches first (E654 [P and OBS]). The 307
quarter-lap landings ($\delta = 1/4, 3/4$) are the block's own pinch points and
sit at phase steps $a/4$, the spacing of the AP's lonely instants $a/8$
doubled — the link to E306 is stated, not checked (E654 [P and OBS]); each is
an exact tie, a point on a wall, an equation in $(p, G, b)$ (E656 [OBS]); the
quarter-step instant $c/(4s)$ fails as a place naming the landing — its
members are walls (E655 [P for the forced part; OBS exact], corrected by E656).
The step rule survives off the rational lattice with no ties (E657 [OBS]) and
is the theorem cited at D3 (E658/E659/E660). At the gap edge the outcome is
cellwise: finitely many cells, each with its landing named by $K'(r)$, the only
change from the plain limit being the pair law at touch points (E663 [P; OBS
exact; PARTIAL]); isolation is a Lean theorem cell by cell with the instant
named for every lap count above a small threshold — 83 landing theorems on
component cells; on gap cells a derived zone chain the cascade follows in 468
of 470 checks, the 2 others point cells at $t_0$ (E664/E665 [L per cell; OBS
script for the union; gap cells PROVISIONAL: covering]) — and the per-cell
work is enumeration, several hundred certificates for six sample families, not
the mechanism (E666, owner correction recorded). In the bulk the landings sit
on the fixed instants of D3 (E636). One order down: the eight-runner outcome is
the six-reading outcome plus one phase of the fastest reading (E671 [P and T;
PROVISIONAL: covering at the hypothesis]); the way the cascade finds the
isolation decomposes level by level into one of three moves per added reading,
the last level a walk over the six's windows in time order (E672/E673 [P for
the step; OBS for the counts; covering on the fit]); the letters are the
setters, a word with its laps is a cone of speeds, and whether the cones fall
into finitely many families is open (E674 [P; OBS]); with laps symbolic
$d_{\min}$ contributes only its arcs, and the cascade lands at the first point
of the six's clear set inside one of them — why that point always exists is
the order-eight obligation (E675/E676 [P; OBS]). In the hole populations the
landing lies in the first component of the common clear set in H1 4,518 of
4,799, H3 1,110 of 1,197, H4 8,453 of 8,985; the 900 later-component landings
are not understood (E670 [OBS and reading]).

What it says about what forces the cascade: the discrete choices are arithmetic
in fractional phases — step rule, window crossings and landings are all
functions of phase steps and quarter-lap-resolved windows, so the displacement
is forced through phase arithmetic, not through integrality.

## D9 (new) — walls as the invariant quantity; wall-skipping

At a pinned neighbour pair the relocation goes first to the right neighbour's
exit, whichever side gives way (E789 [P; OBS exact]); from a pinned pair the
relocation lands at the first lonely instant after $R^*$ of the arrangement
itself (E790 [L, with [PROVISIONAL: counting tool] at
`exists_fixed_of_lonely`; P for the limit; OBS exact]). The neighbour pair
$(L, Q)$ CAN recur at the relocated landing, so E784(a) as stated is false
[P, by exact counterexamples]; the quantity that changes at every pinned
relocation is the wall, not the neighbour pair — the relocated landing is never
again $L$ on $1/8$ with $Q$ on $7/8$ (E791 [P; OBS exact, 54,912 untied pinned
instants]). The wall exclusion is in Lean [L]; $s_0$ CAN be a wall of $(L,Q)$
[P, eight exact arrangements], and there the relocation skips it and lands at
the next lonely instant; for rational readings $s_0 \le (8D-1)R^*$ (E792 [L;
P; OBS exact 8/8]). Integer walls: with every $R^*\rho_y$ an integer, $s_0$ is
a wall of $(L,Q)$ only with $g = \gcd > 1$, and the wall recurs at every
$R^*(1 + 8t/g)$; the relocation skips it, derived in 6/6 (E793 [P; OBS
exact]); the structure is five Lean theorems (E796 [L]). The owed half, (b)
"the relocations stay bounded", is by E772 the isolation of $w$ and is not
weaker; no result about boundedness is claimed, and rule 4's "unbounded
relocation forces two runners at one speed" remains the owed step (E794
[confirms; nothing new]). Survival of a piece under the deformation has the
first-order law $\delta_e/d_e \le \delta_o/d_o$ (E795 [L], cited at D5).

What it says about what forces the cascade: what advances under a deviation is
not which neighbours meet but which wall they meet — the wall is the invariant
currency of the displacement, and "skipping" is exactly landing at the next
wall that is not the same wall.

## D10 (new) — the gate-island / relay / path-chain structure

The wall-window split and its words: a window is passed in one move exactly
when some $F$ reading lies in $((8k-1)/(8a), (8k+1)/(8b))$, possible only when
$b/a < (8k+1)/(8k-1) \le 9/7$ (E930 [P; OBS exact; PARTIAL]); every multi-move
pass is a one-move pass of the sub-window between consecutive states, with
consecutive setters in reading ratio inside $((8k'-1)/(8k+1), (8k'+1)/(8k+1))$
(E931 [P; OBS exact, 0 failures; item 1(c) PROVISIONAL: covering]); in
lap-ratio form the words number 11 in Z16, 15 in Q and 25 in W40, and the word
set grows with the readings' scale, so a fixed finite set is not shown (E932
[P; OBS]); all of it holds with 0 failures on E340's 110,081 members, gate
crossers included (E933 [OBS exact]); the Lean core is `WallWindowLaw.lean`
(E934 [L], scoped as at D3).

Gate islands: a reading can carry the landing past its window only through a
gate island that meets the window's pass set (E947 [P for item 2; OBS]); an
island is an interval whose ends are $r_k = \rho\, r_j$ for one frozen reading
$r_j$ and one ratio $\rho = (8m+1)/(8m'-1)$ or its inverse (or $r_k = 8m'-1$ at
$R = 1$) — exit–entry ratio equalities; 150 relations, 80 ratios in the
catalogue (E948 [P for item 2; OBS]); for each of E340's 4,939 crossers some
non-closer reading cannot be moved between its neighbours to carry the landing
past the landing window's end, with an exact reason at the member, cell-wide by
an exact Farkas certificate in 2,607 (E949 [OBS exact; P for the certificates;
PARTIAL]); the certificates reduce to one reading at a time — 1,982 rigid
two-reading pins, 625 one-ratio blocks fixed by one to four of the path's zone
memberships (E951 [T as counted]); three of the open items (reading 5's missing
class N, the $10^{-2}$ width, the 209 narrowest-island crossers) are statistics
of E340's member list, not cascade facts (E950 [OBS exact]).

The relay: every landing read is a start point carried by at most six hand-offs
of zones, each stretching the reach by a numerator ratio of the cascade's own
zones; the cap is at most 1.1085… (steer) times the landing in the second
stretch and lies inside the landing's own stretch in all 248,980 (E954 [P for
cap ≥ landing; OBS exact; PARTIAL]); the relay is a bookkeeping of zone
positions (E955 [P; T exact for counts; PARTIAL]); the rotation's intermediate
$c(t)$ for $0 < t < 1$ is not the state of any arrangement, and E955's items 5–
7 are withdrawn as statements about arrangements (E956 [T exact; PARTIAL]).

Chain-shift seams: the move from the first stretch to the second acts on the
blocking chain by one number per reading, $D_y$ — every seam stepping up in $D$
loses overlap by the step and every seam stepping down gains it [P]; no down
seam opens; the second stretch's gaps lie inside the gaps the carried chain
leaves on its own (E958 [P for the seam rule; T exact for counts; PARTIAL]);
the shift goes up between 7/22 and 12/19 of the time; the fewest up steps per
seam count (6 at 15–17 seams, 10 at 27) is not explained (E959 [P for the
bounds; T exact; PARTIAL]); most second-stretch gaps (173,435 of 284,446) lie
between two zones of the first stretch's own carried chain that were not
neighbours there (E957 [T exact; PARTIAL]).

The path law: along a straight line of real arrangements from the AP, the
landing starts at the AP's clear point 3 (or 5), moves by up, down and hand
events, and enters the second stretch by an upward jump (E960 [T exact at every
event found; float grid; PARTIAL]); the cascade's order is broken only on
paths whose landing jumps back (E961 [T exact; PARTIAL]); a "backward jump" is
not a move back — the chain changes only where one zone edge meets one of its
stops and nothing before that stop changes [P], and down events are cuts
(33,604/33,604): at one of the cascade's stops a single reading is in the way,
its zone's entry passes that stop, and the cascade stops there (E962 [P; T
exact; PARTIAL]).

The AP-chain-following law and decisions: the cascade follows the AP's own
chain of isolation $1 \to 9/7 \to 3/2 \to 9/5 \to 9/4 \to 17/7 \to 3$ until the
first stop where one ratio of the arrangement has passed its threshold, and
leaves it there (47,458/47,458); behind the departure, 154,523 of 154,578
changes are detours that rejoin within five zones (E963 [T exact; PARTIAL]);
every decision, at any stop, is one speed ratio against a fraction $(8a \mp
1)/(8b + 1)$ (E964 [P; T exact]); the chain for the first $m$ moves is the same
for every arrangement that reads the consulted comparisons the same way, and
the consulted comparisons are finitely many per stop (E965 [L; T exact
286,985/286,985]); chain counts grow 12,599 / 140,727 / 670,641 for $\rho_7
\le 9 / 17 / 25$ and do not level off for $d_{\max} > 7$ in the sample (E966
[T exact; VERIFIED]); the unit to catalogue for G2 is the move with scale
removed (E967 [no run]). The equal-exit label (smaller reading) is a tested
convention of the ratio chain, not the cascade's decision — correction of
E968/E969 recorded (E970). On the second window: the floor of two gaps holds
under exact search and LP closure (E971 [T exact; LP "no" is float, steer]);
it splits at 12 — the cascade's gap below, another gap above (E972 [T exact;
PARTIAL]); E971's carried-chain proposal is withdrawn against E957 item 2, and
the floors of 6 belong to the sweep chain, a construction, not the cascade's
chain — the cascade's chain gives 4 openings and 5 up seams (E973 [T exact;
PARTIAL]). Arc structure: no second-arc start in these populations is a
first-arc start; 45,451 of 49,025 second-arc landings have a (type, word) no
first-arc landing has (E953 [P for the first-arc start; OBS exact; PARTIAL]).
Type growth past the gate: labels without the lap gain 31 types J1→J2 and none
J2→J3, while in window A they do not stop growing at J3 — 8 types new at J3,
each carried at its witness by a reading above 17; one is explained at the
level of the tree (speed 15 leaves its lap 6 at $49/15$, speed 7 enters its lap
3 only at $23/7$, since $343 < 345$), and for the type as a whole the
exhaustion still rests on float LP (steer) (E1013–E1020 [T exact witnesses;
enumeration completeness and word filter on float LP bounds, steer; PARTIAL]).

What it says about what forces the cascade: the path is a word over finitely
decided ratio comparisons, anchored to the AP's own chain until a threshold is
crossed, capped by six relay hand-offs and carried by exit–entry ratio
equalities — the force is a chain of local decisions, not a global search.

## D11 (new) — the crossing chain and the first-zone-run law

Through the gate the landing splits into two parts: $a_1$, the slow set's own
first clear instant at or after 9 ($d_{\min}$'s exit), and the excess $R^* -
a_1$ that the fast readings add (E1001 [OBS exact; PARTIAL]). On E340's
crossers an opening at or after 11 needs a revisit in the slow set's chain from
9, and a revisit needs two bridging moves (E1002 [T exact; P per case,
PROVISIONAL: covering; PARTIAL]) — corrected: on the slow side alone five
readings can open at or after 11 (34 sets, all at their parent's opening), and
E1002 item 4's reading is withdrawn (E1003 [T exact]). Every revisit in these
slow chains is bridged by reading 2 (E1004 [P; T exact]); a repeated setter is
a proxy — the object is a whole clear gap crossed after 9, in 544 of the 4,726
six-reading sets, not 395; E1004's comparison-of-moves test is withdrawn as
restating the definition (E1005 [P; T exact; PROVISIONAL: covering; PARTIAL]).
Every crossing of a whole clear gap after 9 needs reading 2 [PROVISIONAL:
covering], by length in 455 of 796 gaps [PROVISIONAL: counting tool] and
through its lap-3 zone in the rest; a crossing is the opening coming after $F$,
and it then comes at least $2/y_F$ after it (E1006 [PROVISIONAL: covering;
counting tool; P; T exact]). The first-zone-run law: the opening after 9 is a
law of first zones — the end of the slow set's run from 9 if it stops at or
before $F$, and a crossing if it passes $F$; every crossing goes through
reading 2's first zone (E1007 [P; PROVISIONAL: covering; T exact, 4,879 of
4,879 slow sets]). Why reading 2: the other readings' first zones break before
$F$ and reading 2's first zone holds the break (E1008 [P given $r_0 < A_0$; T
exact; PROVISIONAL: covering]); a crossing needs a first zone exiting after
$F$, and in 156 of the 544 that zone is reading 2's alone (E1009 [P;
PROVISIONAL: covering]); in every crossing that needs reading 2 for a bridge,
the zone that could carry the others past $F$ starts after their run ends
(E1010 [T exact; PROVISIONAL: covering]). The five not-understood items of
E1005–E1010 are held open by the owner's ruling (E1012; carried in every later
Consequence entry's open list). On the frame these entries moved nothing:
locating is the move rule's, and the displaced isolation being there to locate
is rule 1's displacement (E1011 [confirms]); the displacement along the path is
described in the record's own objects — an untouched prefix of the AP's chain,
a departure stop fixed by ratio thresholds, then a chain fixed by its ratio
comparisons (E962–E965) — and the step after that, of record, is E967's test;
E1011's Proposed is withdrawn (E1012 [P, L; T on E954's populations]).

What it says about what forces the cascade: past the gate, whether the
displacement lands late is decided on the slow side alone by a first-zone run —
a whole clear gap can be crossed only through reading 2's first zone, so the
force localises to a single-reading bottleneck in the slow chain.

## D12 (new) — quantitative conditions

Escape-phase law [L]: if reading $i$ of $w$ is within $1/8 - \delta$ of the
subject's slot at $t$ and $g$ is isolated at $t$, then $\delta \le |\Delta_i|
\cdot |t|$; rule 4's separation is present in every escape at a rational limit,
as a pair across the approach; a divergence at an isolated injective limit
needs a touch-only arrangement with no singleton mirror pair [P], and none
occurs to $H = 24$ (E926 [L; P; OBS exact]). StrongGate [L;
PROVISIONAL: covering on the stated range; P by exact computation, not in
Lean]: `Reach 5 6` for every five readings with the second slowest at most
256, so of the five readings other than $d_{\min}$ and the setter $x$, a
StrongGate violation needs at least four above 256 (E804; the earlier
0-violations null is recorded as forced — correction noted in the entry).
Finite outcomes: outcomes named by $S$ are finitely many iff $R^*$ is bounded
(E938 [P], cited at D7). $R^*$ bounds: with one fast reading the bound is
computed exactly per slow set and $R^* \le 15$ on both populations (E939 [OBS
exact; P per set, PROVISIONAL: covering]); no crosser survives the grid lift —
all 7,567 lifted landings land at most 7, at a point only reading 7 blocked
(E974 [T exact; PARTIAL]); with two fast readings up to 25 the extended walk
bounds $R^*$ at about 10.887 or less on the slow sets run (E976 [T exact;
PARTIAL]); a fast reading above a cutoff $Z$ enters the bound only through
slack $2/Z$ per window end, so the walks need no cap, and on the grid no pair
and no triple crosses the gate (E977/E978 [P per set, PROVISIONAL: covering; T
exact for the checks]). The neighbour-window bound: $\min_k B_k$ is the end of
the landing window exactly when one reading, held between its neighbours,
cannot get past the landing's six-window from any position (E945 [P for item
1; OBS]); $B_k$ is the latest of those landings, rounded up to its six-window's
end (E946 [OBS]); in all 4,939 crossers the minimum is exactly that end (E941
[OBS exact; PROVISIONAL: covering]).

Second pinning, quantitative: whether the fast reading has a second pinning
component is decided by the slow readings alone — window 1 must allow a second
lap ($s_6 > 105/17$) and a window-2 interval must overlap it; in families
$\alpha$ and $\beta$ this comes down to closed link inequalities (96/96) (E990
[P per member; T exact; P per family]); every pass interval of $f$'s other laps
is removed by window 1, 2 or 3, and no member needs a fourth window (E991@23058
[P per member; T exact; L PROVISIONAL: covering through E445's bound]); the
108 residual members fall into seven setter patterns, and on four shapes
covering 102 of the 108 the cut-off is a closed inequality in the slow
readings, matching exactly on every crosser with that shape (367, 435, 504,
21) (E992@23131 [P per shape; T exact; P per member]); the order of the gaps,
with the keep links, does not force the third window's cut-off (18,918
relaxation points; every relaxation point has an empty $A_1$ through a window
the relaxation leaves out) — what forces the cut-off is the rest of the window
structure, which is not derived (E993@23199 [T exact; L PROVISIONAL:
covering]); at CELL — the order of every slow zone endpoint $(8j \pm 1)/s_i$
in $[1,7]$ — window 3's cut-off is forced on 235 of 235 with exact Motzkin
certificates, for every slow set in those 76 cells; at TYPE it is forced on 87
and not forced on 148 (E994@23257 [P per cell; T exact; PROVISIONAL: covering
through E930 item 1]); and the withdrawal: E992's general item (that three or
more windows leave no second component) does not hold for every slow set and is
withdrawn as a statement over all slow sets — exact witnesses in 6
two-component cells, five of the 6 with three first-arc windows (E996 [P per
cell; T exact; PROVISIONAL: covering]); E992's per-shape inequalities stand as
tested on the 108.

What it says about what forces the cascade: the cascade's large-scale behaviour
— finite outcomes, gate crossing, second pinning — is governed by explicit
closed inequalities in the readings ($R^*$ bounds, ratio slacks, slow-window
arithmetic), so the force is quantitative and checkable per arrangement.

## D13 (new) — base-free displacement theorems

The view, base-free: the subject is lonely at $t$ exactly when every reading is
AP/grid-ok at scale $1/(8t)$, for every arrangement injective or not and every
$t > 0$ (E741 [L]; uniqueness with E739 [L]). The general-base conditions: (P)
in the non-subject branch (mover beyond the least frozen reading) the AP enters
only as the frozen set and that set's exact lonely pieces; the hold step and
the landing step use only the pieces and the mover's reading (E743 [L for the
files read; PARTIAL]); (H) frozen statuses ok at every scale from $a$ down to
$7a/9$ suffice for every mover beyond $a$ — `lonely_of_frozen_window`, NO
hypothesis on the base (E744 [L; PROVISIONAL: covering and counting tool]);
at the AP that window exists exactly when $d_{\max} \le 49a/9$ (6 of 16
tables), the other 10 holding through two or three pieces with disjoint
failing sets — the disjointness not understood (E744). The hold step is in
Lean for any frozen set: the first piece fails iff the mover is captured at the
bound (`first_fail_iff_captured`), and `lonely_two_scale` gives a lonely
instant when each captured interval lands in one clear window there (E746 [L;
PROVISIONAL: covering and counting tool]); the mover captured at the bound is
read again at a frozen reading's class-1 instant $(8M+1)/(8d)$ (E745 [derived;
PROVISIONAL: covering]). The landing, base-free: for any arrangement the
cascade's landing is the least class-1 instant at which every reading is good
in that instant's own view (E754 [L], cited at D3). The in-piece equivalence:
the chain fixes inside a frozen piece iff the free readings are lonely at some
instant of $[l, r]$, and where it fixes it fixes at the least such instant
(E758 [L; PROVISIONAL: counting tool on the termination step]; OBS exact for
the sweep); $F$ is lonely somewhere in $[l, r]$ iff $F$ is lonely at $l$ or at
one of its own openings $(k + 1/8)/d$ in $(l, r]$ (E759 [L; OBS exact]);
owner reassessment of record: the in-piece question is an equivalent form, not
a reduction, and "the six's 1/8-pieces do not all lie inside blocked zones of
one reading" is also an equivalent form of LonelyRunnerAt8 (E759). The
covering-statement form: the cycle side of the middle-bound program does not
alone exclude strips — the exclusion, if true, is a covering statement in the
record's own Lemma-2 form (E841 [T; OBS]). Withdrawal of record: E750–E753
(the displaced-clear arc steps for off-whole-number frozen readings) are
withdrawn as a route; their Lean statements about the class-1 view stay true
(E754).

What it says about what forces the cascade: the hold-and-landing step of the
displacement does not need the AP — any frozen base whose statuses are clear on
a window down to $7a/9$ carries every mover beyond it — so the displacement
mechanism is base-free, and the remaining content is equivalent-form
restatements unless the frozen pieces force the free readings' openings.

---

## Changes from v1

- **D1**: structure and the $\varphi(8)$ law unchanged (still [L]); added the
  base-free view formalism and uniqueness (E739, E741), the residue
  classification at the first instant (E740), the mod-8 reduction at $t =
  1/8$ (E785), the half-step lemma (E649), and the class-1 rotation/conflict
  arithmetic with the $-7^{-1}$ residue (E747–E749). Grades carried per entry.
- **D2**: "is a deviation" upgraded from slogan to theorem of record for
  admissible arrangements, with uniqueness (E739) and moves as view changes
  (E742); "does not destroy" made quantitative (E626, E772); the frame
  re-confirmed by the withdrawal of an existence-as-open entry
  (E923@19680 → E924@19697); the question split into locating vs there-to-be-
  located (E1011); displacement regularity added (E735, E736, E725, E732,
  E738, E775). Drove: reader_03/04 rows and the E924 withdrawal.
- **D3**: definition unchanged; added the Lean pointer chain (E786), the
  least-good-class-1-instant form of the landing (E754, E757), the bulk's
  fixed instants (E636), the zone-walk character and its uniqueness (E682,
  E683, E689, E694, E695), the step-rule theorem (E658–E660), the
  wall-window split and its Lean core with its exclusions (E929, E934), the
  closed-form landings for the $(1,\dots,7,X)$ and $(1,\dots,6,X,Y)$ families
  (E777, E779–E782, E783), the AP-chain-following law (E963), and finite
  arrival (E857).
- **D4**: the "only neighbours bind" claim now has a proved ordered-arrangement
  form (E765); added the only-in-the-way speeds reading (E787), the
  neighbour-pair class and its 42 cap (E784), the ahead-edge and window
  reading of the landing (E680, E681), the hole characterization (E667, E668,
  E669), and the one-reader arc stability on E340 (E940).
- **D5**: the grid certificate count completed — every grid subject in [1..16]
  (E624; v1 recorded 1,008 of 1,024); residual certificates and the
  threshold/minimum-of-linear-thresholds closed form (E625); the local
  obligation discharged under LDC with the uniform bound identified as what
  remains (E627, E629); first-order survival named in Lean (`fo_iff`, E795,
  E772); speed radii $1/12$ vs $1/8$ with the end-subject open piece (E765);
  G1-G6 regularity noted (E735). Covering tags unchanged.
- **D6**: added the pair-wall list and the AP's own two walls (E767), the
  finiteness of wall kinds with lap growth (E768–E770), the
  pinch/left-end-hand class-change law (E802), the seam-plane weight cycles
  (E838), the short-window mechanism (E943, E944), BLOCKED points (E936), and
  the tuple-level width route (E982). The v1 sign-pattern claim untouched.
- **D7**: stays open, unchanged in content; added the route shapes now of
  record — the one-premise reductions (E763, E764), the equivalence web
  (E771, E772, E773), the band/tail assembly with its exactly-named OWED set
  (E925, E983@22882, E997@23399, E997-AMEND-2), G2 = $R^*$ boundedness
  (E938), and the owner rulings (E783, E754, E759, E1000). The band program
  explicitly does NOT supply the displacement derivation (E925).
- **Added D8–D13** as above. Clustering note: the suggested grouping is
  adopted as-is because the entries fall into it cleanly; three placement
  decisions recorded here — (i) the wall-window split (E929–E934) sits in D10
  (structural), not D12; (ii) the second-pinning entries E990–E996 (by @line:
  the Claude-session rows) sit in D12 since their content is closed
  inequalities and cut-offs; (iii) the brief's "7/9 threshold" resolves to
  E744's $7a/9$ window, recorded in D13, and E930's $9/7$ one-move ratio,
  recorded in D10; no single entry carries a "7/9 threshold" in the
  AP-chain law, whose content (five-zone rejoins) is E963.

## Open

D7 stays open (the uniform statement; WindowBound; LonelyRunnerAt8; the
displacement derivation itself, OWED per E925). The tables' open columns
accumulate, grouped by object; each item carries the grade of the entry that
opened it.

**The uniform statement and its routes**
- Symbolic displacement beyond $1/16$ for several runners deviating together
  (E431 as restated by E764 [L modulo premise]).
- BandCertData6 and TailBelow17 remain the exactly-named OWED set: the
  band-wide covering stays data-side [PROVISIONAL: covering] (E986, E995);
  the h2529 schema-2 tails in flight (E995, E994@23331); the [41,43)
  remainder campaign (~2.59M roots, E994@23331); the X24 census re-run after
  the range-convention fix (E988's 142,231/36,779 measured pre-fix); cap51's
  compile tail and the two kernel files (E991@23115); four `native_decide`
  checks needing kernel restatement and the lost E859–E862 dispatch modules
  (E983@22882).
- The C3 route: `boxAdmit_of_kill`'s hypotheses jointly unsatisfiable as
  stated (E917 [L]); the column-death certificates do not discharge
  BandCertData (correction by E925 to E923-c/d); OWED(b) not vacuous — 9,765
  boxes carry 742,648 reach leaves (E935 [OBS exact]); why `reach_utc` never
  prunes in the 446 boxes: not understood (E935).
- Bridge $\gamma$: the fixed-edge atoms cannot prove the chamber-uniform cover;
  the two resolution paths (sub-chamber re-keying; multi-component running
  intersection) not built (E915); path (a) measured unable to close $\gamma$;
  the intersection-form lemma provable, if at all, from the K6 structure
  (E920); the join itself data-side; an $\mathbb{R}$-tail K6 decomposition
  scoped honestly (E912). Three named unknowns of the campaign: grammar
  stability (with E907's corrections: deg $\le 3$ false for 93 patterns;
  real-positive not universal), bridge $\gamma$ + $\mathbb{R}$-transport, and
  the upstream-cycle lemma; E862's unbounded types genuinely open (E914).
- `nearLinePlane` is NEW MATHEMATICS, not yet stateable (E997-AMEND-2).
- NStarK 6 and NStarK 7 stay OWED until the window comes from where the
  cascade lands; the E987/E988 line paused by ruling (E1000); the
  rotation-backward regime not landed (E988@23333); unrestricted DfsPruneDom
  is false at the pilot leaf, sound against zone-form chains only (E909).
- Word/box residue: `NoClearPointWordRealized` false as written, repair named
  (E869); the counterexample's box class needs a different kill; box-scoped
  word extraction and family exhaustiveness live (E878); the spine boxes
  appear $W_1$-clear on 373,500 exact grid instances — if the continuous
  statement holds the word hypothesis discharges vacuously (E880@19095 [T
  exact-grid]); the march-death uniformity for every member and the B-free
  translation (E888–E892); whether reach is bounded for every $B$ (E877Z,
  E881, E882); V3 frontier ($\rho_6 > 17$, $\rho_7 \ge 25$): is the
  race-death certificate chamber-uniform (E877@18898); the 2,329 boxes' four
  named data items (E889); E895's B36 run undecided.

**Named not-understood mechanism items**
- The 900 later-component hole landings: no artifact, no mechanism (E670).
- Why the cascade always lands; whether every arrangement falls in finitely
  many speed-defined classes (E670, E676, E682, E717).
- Why the overlapping zones that contain 0 always end (E682/E683, the aim's
  open item per E717).
- E340 crossers: why every crosser has a non-closer reading whose gate islands
  miss the landing window's pass set; the 209 narrowest-island crossers; why
  reading 5 is never class N and the $10^{-2}$ width (reduced to member-list
  statistics by E950); which phase-1 window the would-pass positions fail
  (answered for the 2,531 pin rows, not the rest) (E947–E951).
- Why $\min_k B_k$ equals the end of the landing window in every crosser; why
  positions that pass $W$ mostly fail window 1; the single fast reading and
  chain crossings below 11; the drop into window 1; the fall of $R^*$ with
  $H$; the long paths near the AP (E938–E944).
- Why every $R^* \ge 11$ member has exactly one reading above $7\,d_{\min}$;
  the bound on $R^*$ itself (E938, still open per E998).
- The crossing chain's five held items: why reading 2 is needed in every
  crossing of the 395; why the other first zones break before $F$; why the
  carrier zone starts so late; $r_0 < A_0$ as a derivation; the 5 of 149; the
  9 second holes; why the holes fall there; why the 1,879 chains using
  reading 2's lap-3 move open before $F$ (E1005–E1010, held by ruling).
- Why two fast readings and a slow set opening at or after 11 do not occur
  together in E340 (E1003).
- The 8 window-A T2 types new at J3: one partly explained (E1019/E1020),
  seven not understood at the level of the move; exhaustion rests on float LP
  (steer) (E1017, E1018).
- What forces the second open gap of $[9,15]$; what covers $[12,15]$ in the
  14; why the first gap ends before 12 (E971, E972).
- Whether the word set is finite over all arrangements (grows Z16→W40, E932);
  whether chain counts level off for $d_{\max} > 7$ (E966); whether the
  relays with numerators are finitely many (E954, E955); what the down events
  do to the order away from the landing (E962); why a path's chain just after
  $\lambda = 0$ goes to 3 or to 5; what the detours behind the departure
  follow (E963); E960's 305 double crossings and the 26 ties and 18 births at
  $\lambda = 1$, not checked (E967).
- What forces at least two open clear intervals in the second stretch; what
  places the 18 seeds and the 111 single-point gaps at touching positions
  (E956); what decides which carried chain zones bound each second-stretch
  gap; what forces at least 6 up seams and 6 openings (E957–E959).
- The E340 population statistics that remain member-list facts: the cap at
  two blockers (E761/E762); why the E731 negative was a search-space property
  (corrected E735); why the fast-six result holds and whether G1–G6 force it
  (E735).
- Second pinning beyond the populations: whether E939's $B(S)$ extends to
  joint passes (E975); four or more fast readings not run (E978, E980); every
  slow set beyond those run; the lap-4 strip $(31,33)$ between grid points and
  outside the box (E980); why no member with three or more first-arc windows
  has a second component on the population (E990, with E996's withdrawal of
  the general item); the 18,918 relaxation points vs window-3's cut-off —
  what in the window structure forces it is not derived (E993@23199); TYPE
  not forced on 148 cells; other cells and windows past the third not decided
  (E994@23257); whether a whole-lap shift can land in the second component of
  the 6 two-component cells; cells farther than one crossed relation from the
  76 (E996).
- Why every conflict of the class-1 view contains the reading 7 is derived
  (E749), but which $d$ the cascade's own landing uses stays open (E748–E753
  open columns, route withdrawn by E754).
- The span of $A_1(S)$ as a closed formula in $S$, and why the largest ratio
  is exactly $13/35$ (E989, E994@23257); what separates the 5 two-component
  members from the 542 (E989).
- The 1/8 end-subject theorems [OWED: compile] (E765, E773); E774's (B) (the
  $d/8$ theorem at every grid) OWED.
- E784(b) entirely: no result about boundedness is claimed (E794); rule 4's
  step ("unbounded relocation forces two runners at one speed") owed (E794,
  E926).
- The residual's shape: the general statement for the residual's shape owed
  (E718–E725); the six-reading core statement (E643/E644 [OWED]);
  ResidualRest6; whether every six-reading set is certifiable (E643, E644).

**Withdrawals of record** (do not re-derive as stated)
- E650/E651 (E649's sparse/dense/middle split and the half-step route;
  template-derived); E655's quarter-step place (corrected E656); E706's
  withdrawal of the seven-zone candidate; E754's withdrawal of E750–E753 as a
  route; E784(a) as stated (false, E791); E806's withdrawal of E82's candidate
  law; E827's classifier false as stated; E923@19680 withdrawn in full by
  E924@19697; E956's withdrawal of E955's items 5–7 as arrangement statements;
  E970's correction of the equal-exit label; E972's withdrawal of E971's
  carried-chain proposal; E976's withdrawal of `joint_bound_v1` and
  `lift_why_v1`; E996's withdrawal of E992's general item; E1003's withdrawal
  of E1002 item 4; E1005's withdrawal of E1004's comparison test; E1012's
  withdrawal of E1011's Proposed; E999's withdrawal of E998's target sentence.
- Instrument corrections carried with their entries: E847's interval hulls are
  descriptive, not certificates (29/33 fail, E916); E832's "none in [25,29)"
  inconsistent with the instrument's 83,641 $\rho_1$-valid roots (spot-check
  discharged, E918); E842's sub-box idealization corrected (E846); E865's
  census is not a kill of the real V3 statement (E873); E888's hinge mislabel
  superseded by E891; E1013's labelled type counts are one-point counts, not
  cells' (E1014, E1015); the E909 zone-form fix; the E898/E988 emitter bugs
  found by kernels; E907's corrections to E902.

**Scope residuals (recurring)**
- Irrational parameters: many laws are tested on rational populations; the
  step rule itself is off-lattice-safe (E657, E660), the gap-edge results and
  the wall-window split are not (E647, E648, E653, E656–E658, E662–E664,
  E666, E671, E674–E677, E929–E932 open columns).
- Heights/ranges not run: $\rho_7 \ge 41$ certificates (E832, E833; E877Z
  correction: open above 41); heights above 44 for the 19-set remainder
  (E760); three or more fast readings past 25 (E976–E978); populations past
  E929's cap; blocks other than six and far groups other than two (E781,
  E782); non-integer speeds in the family theorems (E782).
- Reproducibility note carried from the tables: E831's RNG seed and start
  order were not banked, so that population is not reproducible bit-for-bit
  (E837).
