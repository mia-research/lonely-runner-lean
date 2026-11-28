import Fresh.BandNoCarve
import Fresh.BandReplayPinchFull
import Fresh.BandRepOffGrand
import Fresh.BandReplayBulkCore

/-!
# The band tranche covering predicates for the composition skeleton

The per-band slots of `Fresh.BandComp.bandCertData6_of_tranches` are stated in the
LANDED TRANCHES' OWN RECORDED-BOX TERMS, so that each slot is dischargeable by `exact`
from a per-chunk totality theorem of the same shape.  The four predicates here are
verbatim re-statements of the landed hypotheses:

* `PinchBoxes g` -- the 509-fold `Fresh.Pinch.InBox 512 kBoxN g` disjunction, the exact
  hypothesis of `Fresh.BandReplayPinchFull.bandPinch_tranche_discharged` (E916; schema 4,
  on the h3 tangency plane `TangentPlane 11 3`, all 509 straddler boxes of `[17,23)`).
* `OffBoxes g` -- the 509-fold `offBoxNLo/Hi` face disjunction, the exact hypothesis of
  `Fresh.BandRepOffGrand.bandCertData6_offplane_slice` (E918; schema 6, the off-plane
  side regions, each box's side condition baked into its certificate).
* `BulkRowCover g` -- the row-membership form of the compressed `[25,29)` bulk table
  (E918; schema 1, 83,641 rho1-valid rows), the exact shape
  `Fresh.BandReplayBulkCore.bandBulk_of_mem` consumes.
* `LeafBoxes3739 g` -- the five D = 32 boxes of the `[37,39)` leaves
  (E918; `Fresh.BandCertDataExt.leaves3739_discharged`).  NOTE: that tranche concludes
  `Fresh.Certs.NoCarve`, which `BandCertData6`'s schema disjunction cannot consume (there
  is no theorem `NoCarve -> BandCertData5`, and none should exist -- the schemas are the
  certificate data, `NoCarve` their conclusion).  The 15 certificates ARE
  `SideWindowCertV` instances, but they are inlined inside the `swc3739_*_noCarve`
  consumption theorems rather than lifted to named records (only
  `Fresh.BandNoCarve.leaves3739_B1_P1pos` is a named term), so the schema-6 wiring of
  the leaf boxes awaits that lift; it is absorbed by the pending `[29,41)` slot.

The covering claim -- that every sorted band tuple lies in some recorded box of its
band's tranche -- stays data-side (rule 7(b), the tranche censuses).  Nothing existing
is edited.
-/

namespace Fresh.BandNoCarve.BandCompBoxes

open Fresh.BandReplayPinchFull
open Fresh.BandRepOff_1 Fresh.BandRepOff_2 Fresh.BandRepOff_3 Fresh.BandRepOff_4

set_option maxRecDepth 800000 in
/-- **The pinch tranche's 509-box covering** (verbatim hypothesis of
`bandPinch_tranche_discharged`). -/
def PinchBoxes (g : Fin 7 → ℝ) : Prop :=
  ((Fresh.Pinch.InBox 512 kBox1 g ∨ (Fresh.Pinch.InBox 512 kBox2 g ∨ (Fresh.Pinch.InBox 512 kBox5 g ∨
(Fresh.Pinch.InBox 512 kBox6 g ∨ (Fresh.Pinch.InBox 512 kBox7 g ∨ (Fresh.Pinch.InBox 512 kBox8 g ∨
(Fresh.Pinch.InBox 512 kBox42 g ∨ (Fresh.Pinch.InBox 512 kBox43 g ∨ (Fresh.Pinch.InBox 512 kBox44 g ∨
(Fresh.Pinch.InBox 512 kBox45 g ∨ (Fresh.Pinch.InBox 512 kBox50 g ∨ (Fresh.Pinch.InBox 512 kBox51 g ∨
(Fresh.Pinch.InBox 512 kBox52 g ∨ (Fresh.Pinch.InBox 512 kBox53 g ∨ Fresh.Pinch.InBox 512 kBox215
g)))))))))))))) ∨ ((Fresh.Pinch.InBox 512 kBox3 g ∨ (Fresh.Pinch.InBox 512 kBox4 g ∨ (Fresh.Pinch.InBox
512 kBox9 g ∨ (Fresh.Pinch.InBox 512 kBox10 g ∨ (Fresh.Pinch.InBox 512 kBox11 g ∨ (Fresh.Pinch.InBox 512
kBox12 g ∨ (Fresh.Pinch.InBox 512 kBox13 g ∨ (Fresh.Pinch.InBox 512 kBox14 g ∨ (Fresh.Pinch.InBox 512
kBox15 g ∨ (Fresh.Pinch.InBox 512 kBox16 g ∨ (Fresh.Pinch.InBox 512 kBox17 g ∨ (Fresh.Pinch.InBox 512
kBox18 g ∨ (Fresh.Pinch.InBox 512 kBox19 g ∨ (Fresh.Pinch.InBox 512 kBox20 g ∨ (Fresh.Pinch.InBox 512
kBox22 g ∨ (Fresh.Pinch.InBox 512 kBox23 g ∨ (Fresh.Pinch.InBox 512 kBox24 g ∨ (Fresh.Pinch.InBox 512
kBox25 g ∨ (Fresh.Pinch.InBox 512 kBox26 g ∨ (Fresh.Pinch.InBox 512 kBox27 g ∨ (Fresh.Pinch.InBox 512
kBox28 g ∨ (Fresh.Pinch.InBox 512 kBox29 g ∨ (Fresh.Pinch.InBox 512 kBox30 g ∨ (Fresh.Pinch.InBox 512
kBox31 g ∨ (Fresh.Pinch.InBox 512 kBox32 g ∨ (Fresh.Pinch.InBox 512 kBox33 g ∨ (Fresh.Pinch.InBox 512
kBox36 g ∨ (Fresh.Pinch.InBox 512 kBox37 g ∨ (Fresh.Pinch.InBox 512 kBox38 g ∨ (Fresh.Pinch.InBox 512
kBox39 g ∨ (Fresh.Pinch.InBox 512 kBox46 g ∨ (Fresh.Pinch.InBox 512 kBox47 g ∨ (Fresh.Pinch.InBox 512
kBox48 g ∨ (Fresh.Pinch.InBox 512 kBox49 g ∨ (Fresh.Pinch.InBox 512 kBox54 g ∨ (Fresh.Pinch.InBox 512
kBox55 g ∨ (Fresh.Pinch.InBox 512 kBox56 g ∨ (Fresh.Pinch.InBox 512 kBox57 g ∨ (Fresh.Pinch.InBox 512
kBox58 g ∨ (Fresh.Pinch.InBox 512 kBox59 g ∨ (Fresh.Pinch.InBox 512 kBox60 g ∨ (Fresh.Pinch.InBox 512
kBox61 g ∨ (Fresh.Pinch.InBox 512 kBox62 g ∨ (Fresh.Pinch.InBox 512 kBox63 g ∨ (Fresh.Pinch.InBox 512
kBox64 g ∨ (Fresh.Pinch.InBox 512 kBox65 g ∨ (Fresh.Pinch.InBox 512 kBox66 g ∨ (Fresh.Pinch.InBox 512
kBox67 g ∨ (Fresh.Pinch.InBox 512 kBox68 g ∨ (Fresh.Pinch.InBox 512 kBox69 g ∨ (Fresh.Pinch.InBox 512
kBox72 g ∨ (Fresh.Pinch.InBox 512 kBox73 g ∨ (Fresh.Pinch.InBox 512 kBox74 g ∨ (Fresh.Pinch.InBox 512
kBox75 g ∨ (Fresh.Pinch.InBox 512 kBox78 g ∨ (Fresh.Pinch.InBox 512 kBox79 g ∨ (Fresh.Pinch.InBox 512
kBox80 g ∨ (Fresh.Pinch.InBox 512 kBox81 g ∨ (Fresh.Pinch.InBox 512 kBox82 g ∨ (Fresh.Pinch.InBox 512
kBox83 g ∨ (Fresh.Pinch.InBox 512 kBox84 g ∨ (Fresh.Pinch.InBox 512 kBox85 g ∨ (Fresh.Pinch.InBox 512
kBox86 g ∨ (Fresh.Pinch.InBox 512 kBox87 g ∨ (Fresh.Pinch.InBox 512 kBox88 g ∨ (Fresh.Pinch.InBox 512
kBox89 g ∨ (Fresh.Pinch.InBox 512 kBox92 g ∨ (Fresh.Pinch.InBox 512 kBox93 g ∨ (Fresh.Pinch.InBox 512
kBox94 g ∨ (Fresh.Pinch.InBox 512 kBox95 g ∨ (Fresh.Pinch.InBox 512 kBox216 g ∨ (Fresh.Pinch.InBox 512
kBox217 g ∨ (Fresh.Pinch.InBox 512 kBox218 g ∨ (Fresh.Pinch.InBox 512 kBox219 g ∨ Fresh.Pinch.InBox 512
kBox220 g)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) ∨
((Fresh.Pinch.InBox 512 kBox21 g ∨ (Fresh.Pinch.InBox 512 kBox34 g ∨ (Fresh.Pinch.InBox 512 kBox35 g ∨
(Fresh.Pinch.InBox 512 kBox40 g ∨ (Fresh.Pinch.InBox 512 kBox41 g ∨ (Fresh.Pinch.InBox 512 kBox70 g ∨
(Fresh.Pinch.InBox 512 kBox71 g ∨ (Fresh.Pinch.InBox 512 kBox76 g ∨ (Fresh.Pinch.InBox 512 kBox77 g ∨
(Fresh.Pinch.InBox 512 kBox90 g ∨ (Fresh.Pinch.InBox 512 kBox91 g ∨ (Fresh.Pinch.InBox 512 kBox96 g ∨
(Fresh.Pinch.InBox 512 kBox97 g ∨ (Fresh.Pinch.InBox 512 kBox98 g ∨ (Fresh.Pinch.InBox 512 kBox99 g ∨
(Fresh.Pinch.InBox 512 kBox100 g ∨ (Fresh.Pinch.InBox 512 kBox101 g ∨ (Fresh.Pinch.InBox 512 kBox102 g ∨
(Fresh.Pinch.InBox 512 kBox103 g ∨ (Fresh.Pinch.InBox 512 kBox104 g ∨ (Fresh.Pinch.InBox 512 kBox105 g ∨
(Fresh.Pinch.InBox 512 kBox106 g ∨ (Fresh.Pinch.InBox 512 kBox107 g ∨ (Fresh.Pinch.InBox 512 kBox108 g ∨
(Fresh.Pinch.InBox 512 kBox109 g ∨ (Fresh.Pinch.InBox 512 kBox110 g ∨ (Fresh.Pinch.InBox 512 kBox111 g ∨
(Fresh.Pinch.InBox 512 kBox112 g ∨ (Fresh.Pinch.InBox 512 kBox113 g ∨ (Fresh.Pinch.InBox 512 kBox114 g ∨
(Fresh.Pinch.InBox 512 kBox115 g ∨ (Fresh.Pinch.InBox 512 kBox116 g ∨ (Fresh.Pinch.InBox 512 kBox117 g ∨
(Fresh.Pinch.InBox 512 kBox118 g ∨ (Fresh.Pinch.InBox 512 kBox119 g ∨ (Fresh.Pinch.InBox 512 kBox120 g ∨
(Fresh.Pinch.InBox 512 kBox121 g ∨ (Fresh.Pinch.InBox 512 kBox122 g ∨ (Fresh.Pinch.InBox 512 kBox123 g ∨
(Fresh.Pinch.InBox 512 kBox124 g ∨ (Fresh.Pinch.InBox 512 kBox125 g ∨ (Fresh.Pinch.InBox 512 kBox126 g ∨
(Fresh.Pinch.InBox 512 kBox127 g ∨ (Fresh.Pinch.InBox 512 kBox128 g ∨ (Fresh.Pinch.InBox 512 kBox129 g ∨
(Fresh.Pinch.InBox 512 kBox130 g ∨ (Fresh.Pinch.InBox 512 kBox131 g ∨ (Fresh.Pinch.InBox 512 kBox132 g ∨
(Fresh.Pinch.InBox 512 kBox133 g ∨ (Fresh.Pinch.InBox 512 kBox134 g ∨ (Fresh.Pinch.InBox 512 kBox135 g ∨
(Fresh.Pinch.InBox 512 kBox136 g ∨ (Fresh.Pinch.InBox 512 kBox137 g ∨ (Fresh.Pinch.InBox 512 kBox138 g ∨
(Fresh.Pinch.InBox 512 kBox139 g ∨ (Fresh.Pinch.InBox 512 kBox140 g ∨ (Fresh.Pinch.InBox 512 kBox141 g ∨
(Fresh.Pinch.InBox 512 kBox142 g ∨ (Fresh.Pinch.InBox 512 kBox143 g ∨ (Fresh.Pinch.InBox 512 kBox144 g ∨
(Fresh.Pinch.InBox 512 kBox145 g ∨ (Fresh.Pinch.InBox 512 kBox146 g ∨ (Fresh.Pinch.InBox 512 kBox147 g ∨
(Fresh.Pinch.InBox 512 kBox148 g ∨ (Fresh.Pinch.InBox 512 kBox149 g ∨ (Fresh.Pinch.InBox 512 kBox150 g ∨
(Fresh.Pinch.InBox 512 kBox151 g ∨ (Fresh.Pinch.InBox 512 kBox152 g ∨ (Fresh.Pinch.InBox 512 kBox153 g ∨
(Fresh.Pinch.InBox 512 kBox154 g ∨ (Fresh.Pinch.InBox 512 kBox155 g ∨ (Fresh.Pinch.InBox 512 kBox156 g ∨
(Fresh.Pinch.InBox 512 kBox157 g ∨ (Fresh.Pinch.InBox 512 kBox158 g ∨ (Fresh.Pinch.InBox 512 kBox159 g ∨
(Fresh.Pinch.InBox 512 kBox160 g ∨ (Fresh.Pinch.InBox 512 kBox161 g ∨ (Fresh.Pinch.InBox 512 kBox162 g ∨
(Fresh.Pinch.InBox 512 kBox163 g ∨ (Fresh.Pinch.InBox 512 kBox164 g ∨ (Fresh.Pinch.InBox 512 kBox165 g ∨
(Fresh.Pinch.InBox 512 kBox166 g ∨ (Fresh.Pinch.InBox 512 kBox167 g ∨ (Fresh.Pinch.InBox 512 kBox168 g ∨
(Fresh.Pinch.InBox 512 kBox169 g ∨ (Fresh.Pinch.InBox 512 kBox170 g ∨ (Fresh.Pinch.InBox 512 kBox171 g ∨
(Fresh.Pinch.InBox 512 kBox172 g ∨ (Fresh.Pinch.InBox 512 kBox173 g ∨ (Fresh.Pinch.InBox 512 kBox174 g ∨
(Fresh.Pinch.InBox 512 kBox175 g ∨ (Fresh.Pinch.InBox 512 kBox176 g ∨ (Fresh.Pinch.InBox 512 kBox177 g ∨
(Fresh.Pinch.InBox 512 kBox178 g ∨ (Fresh.Pinch.InBox 512 kBox179 g ∨ (Fresh.Pinch.InBox 512 kBox180 g ∨
(Fresh.Pinch.InBox 512 kBox181 g ∨ (Fresh.Pinch.InBox 512 kBox182 g ∨ (Fresh.Pinch.InBox 512 kBox183 g ∨
(Fresh.Pinch.InBox 512 kBox184 g ∨ (Fresh.Pinch.InBox 512 kBox185 g ∨ (Fresh.Pinch.InBox 512 kBox186 g ∨
(Fresh.Pinch.InBox 512 kBox187 g ∨ (Fresh.Pinch.InBox 512 kBox188 g ∨ (Fresh.Pinch.InBox 512 kBox189 g ∨
(Fresh.Pinch.InBox 512 kBox190 g ∨ (Fresh.Pinch.InBox 512 kBox191 g ∨ (Fresh.Pinch.InBox 512 kBox192 g ∨
(Fresh.Pinch.InBox 512 kBox193 g ∨ (Fresh.Pinch.InBox 512 kBox194 g ∨ (Fresh.Pinch.InBox 512 kBox195 g ∨
(Fresh.Pinch.InBox 512 kBox196 g ∨ (Fresh.Pinch.InBox 512 kBox197 g ∨ (Fresh.Pinch.InBox 512 kBox198 g ∨
(Fresh.Pinch.InBox 512 kBox199 g ∨ (Fresh.Pinch.InBox 512 kBox200 g ∨ (Fresh.Pinch.InBox 512 kBox201 g ∨
(Fresh.Pinch.InBox 512 kBox202 g ∨ (Fresh.Pinch.InBox 512 kBox203 g ∨ (Fresh.Pinch.InBox 512 kBox204 g ∨
(Fresh.Pinch.InBox 512 kBox205 g ∨ (Fresh.Pinch.InBox 512 kBox206 g ∨ (Fresh.Pinch.InBox 512 kBox207 g ∨
(Fresh.Pinch.InBox 512 kBox208 g ∨ (Fresh.Pinch.InBox 512 kBox209 g ∨ (Fresh.Pinch.InBox 512 kBox210 g ∨
(Fresh.Pinch.InBox 512 kBox211 g ∨ (Fresh.Pinch.InBox 512 kBox212 g ∨ (Fresh.Pinch.InBox 512 kBox213 g ∨
(Fresh.Pinch.InBox 512 kBox214 g ∨ (Fresh.Pinch.InBox 512 kBox221 g ∨ (Fresh.Pinch.InBox 512 kBox222 g ∨
(Fresh.Pinch.InBox 512 kBox223 g ∨ (Fresh.Pinch.InBox 512 kBox224 g ∨ (Fresh.Pinch.InBox 512 kBox225 g ∨
(Fresh.Pinch.InBox 512 kBox226 g ∨ (Fresh.Pinch.InBox 512 kBox227 g ∨ (Fresh.Pinch.InBox 512 kBox228 g ∨
(Fresh.Pinch.InBox 512 kBox229 g ∨ (Fresh.Pinch.InBox 512 kBox230 g ∨ (Fresh.Pinch.InBox 512 kBox231 g ∨
(Fresh.Pinch.InBox 512 kBox232 g ∨ (Fresh.Pinch.InBox 512 kBox233 g ∨ (Fresh.Pinch.InBox 512 kBox234 g ∨
(Fresh.Pinch.InBox 512 kBox235 g ∨ Fresh.Pinch.InBox 512 kBox236
g)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
∨ ((Fresh.Pinch.InBox 512 kBox237 g ∨ (Fresh.Pinch.InBox 512 kBox238 g ∨ (Fresh.Pinch.InBox 512 kBox239
g ∨ (Fresh.Pinch.InBox 512 kBox240 g ∨ (Fresh.Pinch.InBox 512 kBox241 g ∨ (Fresh.Pinch.InBox 512 kBox242
g ∨ (Fresh.Pinch.InBox 512 kBox243 g ∨ (Fresh.Pinch.InBox 512 kBox244 g ∨ (Fresh.Pinch.InBox 512 kBox246
g ∨ (Fresh.Pinch.InBox 512 kBox247 g ∨ (Fresh.Pinch.InBox 512 kBox248 g ∨ (Fresh.Pinch.InBox 512 kBox249
g ∨ (Fresh.Pinch.InBox 512 kBox258 g ∨ (Fresh.Pinch.InBox 512 kBox259 g ∨ (Fresh.Pinch.InBox 512 kBox260
g ∨ (Fresh.Pinch.InBox 512 kBox261 g ∨ (Fresh.Pinch.InBox 512 kBox262 g ∨ (Fresh.Pinch.InBox 512 kBox263
g ∨ (Fresh.Pinch.InBox 512 kBox264 g ∨ (Fresh.Pinch.InBox 512 kBox265 g ∨ (Fresh.Pinch.InBox 512 kBox266
g ∨ (Fresh.Pinch.InBox 512 kBox267 g ∨ (Fresh.Pinch.InBox 512 kBox268 g ∨ (Fresh.Pinch.InBox 512 kBox269
g ∨ (Fresh.Pinch.InBox 512 kBox272 g ∨ (Fresh.Pinch.InBox 512 kBox273 g ∨ (Fresh.Pinch.InBox 512 kBox274
g ∨ (Fresh.Pinch.InBox 512 kBox275 g ∨ (Fresh.Pinch.InBox 512 kBox286 g ∨ (Fresh.Pinch.InBox 512 kBox287
g ∨ (Fresh.Pinch.InBox 512 kBox288 g ∨ (Fresh.Pinch.InBox 512 kBox289 g ∨ (Fresh.Pinch.InBox 512 kBox292
g ∨ (Fresh.Pinch.InBox 512 kBox293 g ∨ (Fresh.Pinch.InBox 512 kBox294 g ∨ (Fresh.Pinch.InBox 512 kBox295
g ∨ (Fresh.Pinch.InBox 512 kBox306 g ∨ (Fresh.Pinch.InBox 512 kBox307 g ∨ (Fresh.Pinch.InBox 512 kBox308
g ∨ (Fresh.Pinch.InBox 512 kBox309 g ∨ (Fresh.Pinch.InBox 512 kBox310 g ∨ (Fresh.Pinch.InBox 512 kBox311
g ∨ (Fresh.Pinch.InBox 512 kBox312 g ∨ (Fresh.Pinch.InBox 512 kBox313 g ∨ (Fresh.Pinch.InBox 512 kBox316
g ∨ (Fresh.Pinch.InBox 512 kBox317 g ∨ (Fresh.Pinch.InBox 512 kBox318 g ∨ Fresh.Pinch.InBox 512 kBox319
g))))))))))))))))))))))))))))))))))))))))))))))) ∨ ((Fresh.Pinch.InBox 512 kBox245 g ∨
(Fresh.Pinch.InBox 512 kBox250 g ∨ (Fresh.Pinch.InBox 512 kBox251 g ∨ (Fresh.Pinch.InBox 512 kBox252 g ∨
(Fresh.Pinch.InBox 512 kBox253 g ∨ (Fresh.Pinch.InBox 512 kBox254 g ∨ (Fresh.Pinch.InBox 512 kBox255 g ∨
(Fresh.Pinch.InBox 512 kBox256 g ∨ (Fresh.Pinch.InBox 512 kBox257 g ∨ (Fresh.Pinch.InBox 512 kBox270 g ∨
(Fresh.Pinch.InBox 512 kBox271 g ∨ (Fresh.Pinch.InBox 512 kBox276 g ∨ (Fresh.Pinch.InBox 512 kBox277 g ∨
(Fresh.Pinch.InBox 512 kBox278 g ∨ (Fresh.Pinch.InBox 512 kBox279 g ∨ (Fresh.Pinch.InBox 512 kBox280 g ∨
(Fresh.Pinch.InBox 512 kBox281 g ∨ (Fresh.Pinch.InBox 512 kBox282 g ∨ (Fresh.Pinch.InBox 512 kBox283 g ∨
(Fresh.Pinch.InBox 512 kBox284 g ∨ (Fresh.Pinch.InBox 512 kBox285 g ∨ (Fresh.Pinch.InBox 512 kBox290 g ∨
(Fresh.Pinch.InBox 512 kBox291 g ∨ (Fresh.Pinch.InBox 512 kBox296 g ∨ (Fresh.Pinch.InBox 512 kBox297 g ∨
(Fresh.Pinch.InBox 512 kBox298 g ∨ (Fresh.Pinch.InBox 512 kBox299 g ∨ (Fresh.Pinch.InBox 512 kBox300 g ∨
(Fresh.Pinch.InBox 512 kBox301 g ∨ (Fresh.Pinch.InBox 512 kBox302 g ∨ (Fresh.Pinch.InBox 512 kBox303 g ∨
(Fresh.Pinch.InBox 512 kBox304 g ∨ (Fresh.Pinch.InBox 512 kBox305 g ∨ (Fresh.Pinch.InBox 512 kBox314 g ∨
(Fresh.Pinch.InBox 512 kBox315 g ∨ (Fresh.Pinch.InBox 512 kBox320 g ∨ (Fresh.Pinch.InBox 512 kBox321 g ∨
(Fresh.Pinch.InBox 512 kBox322 g ∨ (Fresh.Pinch.InBox 512 kBox323 g ∨ (Fresh.Pinch.InBox 512 kBox324 g ∨
(Fresh.Pinch.InBox 512 kBox325 g ∨ (Fresh.Pinch.InBox 512 kBox326 g ∨ (Fresh.Pinch.InBox 512 kBox327 g ∨
(Fresh.Pinch.InBox 512 kBox328 g ∨ (Fresh.Pinch.InBox 512 kBox329 g ∨ (Fresh.Pinch.InBox 512 kBox330 g ∨
(Fresh.Pinch.InBox 512 kBox331 g ∨ (Fresh.Pinch.InBox 512 kBox332 g ∨ (Fresh.Pinch.InBox 512 kBox333 g ∨
(Fresh.Pinch.InBox 512 kBox334 g ∨ (Fresh.Pinch.InBox 512 kBox335 g ∨ (Fresh.Pinch.InBox 512 kBox336 g ∨
(Fresh.Pinch.InBox 512 kBox337 g ∨ (Fresh.Pinch.InBox 512 kBox338 g ∨ (Fresh.Pinch.InBox 512 kBox339 g ∨
(Fresh.Pinch.InBox 512 kBox340 g ∨ (Fresh.Pinch.InBox 512 kBox341 g ∨ (Fresh.Pinch.InBox 512 kBox342 g ∨
(Fresh.Pinch.InBox 512 kBox343 g ∨ (Fresh.Pinch.InBox 512 kBox344 g ∨ (Fresh.Pinch.InBox 512 kBox345 g ∨
(Fresh.Pinch.InBox 512 kBox346 g ∨ (Fresh.Pinch.InBox 512 kBox347 g ∨ (Fresh.Pinch.InBox 512 kBox348 g ∨
(Fresh.Pinch.InBox 512 kBox349 g ∨ (Fresh.Pinch.InBox 512 kBox350 g ∨ (Fresh.Pinch.InBox 512 kBox351 g ∨
(Fresh.Pinch.InBox 512 kBox352 g ∨ (Fresh.Pinch.InBox 512 kBox353 g ∨ (Fresh.Pinch.InBox 512 kBox354 g ∨
(Fresh.Pinch.InBox 512 kBox355 g ∨ (Fresh.Pinch.InBox 512 kBox356 g ∨ (Fresh.Pinch.InBox 512 kBox357 g ∨
(Fresh.Pinch.InBox 512 kBox358 g ∨ (Fresh.Pinch.InBox 512 kBox359 g ∨ (Fresh.Pinch.InBox 512 kBox360 g ∨
(Fresh.Pinch.InBox 512 kBox361 g ∨ (Fresh.Pinch.InBox 512 kBox362 g ∨ (Fresh.Pinch.InBox 512 kBox363 g ∨
(Fresh.Pinch.InBox 512 kBox364 g ∨ (Fresh.Pinch.InBox 512 kBox365 g ∨ (Fresh.Pinch.InBox 512 kBox366 g ∨
(Fresh.Pinch.InBox 512 kBox367 g ∨ (Fresh.Pinch.InBox 512 kBox368 g ∨ (Fresh.Pinch.InBox 512 kBox369 g ∨
(Fresh.Pinch.InBox 512 kBox370 g ∨ (Fresh.Pinch.InBox 512 kBox371 g ∨ (Fresh.Pinch.InBox 512 kBox372 g ∨
(Fresh.Pinch.InBox 512 kBox373 g ∨ (Fresh.Pinch.InBox 512 kBox374 g ∨ (Fresh.Pinch.InBox 512 kBox375 g ∨
(Fresh.Pinch.InBox 512 kBox376 g ∨ (Fresh.Pinch.InBox 512 kBox377 g ∨ (Fresh.Pinch.InBox 512 kBox378 g ∨
(Fresh.Pinch.InBox 512 kBox379 g ∨ (Fresh.Pinch.InBox 512 kBox380 g ∨ (Fresh.Pinch.InBox 512 kBox381 g ∨
(Fresh.Pinch.InBox 512 kBox382 g ∨ (Fresh.Pinch.InBox 512 kBox383 g ∨ (Fresh.Pinch.InBox 512 kBox384 g ∨
(Fresh.Pinch.InBox 512 kBox385 g ∨ (Fresh.Pinch.InBox 512 kBox386 g ∨ (Fresh.Pinch.InBox 512 kBox387 g ∨
(Fresh.Pinch.InBox 512 kBox388 g ∨ (Fresh.Pinch.InBox 512 kBox389 g ∨ (Fresh.Pinch.InBox 512 kBox390 g ∨
(Fresh.Pinch.InBox 512 kBox391 g ∨ (Fresh.Pinch.InBox 512 kBox392 g ∨ (Fresh.Pinch.InBox 512 kBox393 g ∨
(Fresh.Pinch.InBox 512 kBox394 g ∨ (Fresh.Pinch.InBox 512 kBox395 g ∨ (Fresh.Pinch.InBox 512 kBox396 g ∨
(Fresh.Pinch.InBox 512 kBox397 g ∨ (Fresh.Pinch.InBox 512 kBox398 g ∨ (Fresh.Pinch.InBox 512 kBox399 g ∨
(Fresh.Pinch.InBox 512 kBox400 g ∨ (Fresh.Pinch.InBox 512 kBox401 g ∨ (Fresh.Pinch.InBox 512 kBox402 g ∨
(Fresh.Pinch.InBox 512 kBox403 g ∨ (Fresh.Pinch.InBox 512 kBox404 g ∨ (Fresh.Pinch.InBox 512 kBox405 g ∨
(Fresh.Pinch.InBox 512 kBox406 g ∨ (Fresh.Pinch.InBox 512 kBox407 g ∨ (Fresh.Pinch.InBox 512 kBox408 g ∨
(Fresh.Pinch.InBox 512 kBox409 g ∨ (Fresh.Pinch.InBox 512 kBox410 g ∨ (Fresh.Pinch.InBox 512 kBox411 g ∨
(Fresh.Pinch.InBox 512 kBox412 g ∨ (Fresh.Pinch.InBox 512 kBox413 g ∨ (Fresh.Pinch.InBox 512 kBox414 g ∨
(Fresh.Pinch.InBox 512 kBox415 g ∨ (Fresh.Pinch.InBox 512 kBox416 g ∨ (Fresh.Pinch.InBox 512 kBox417 g ∨
(Fresh.Pinch.InBox 512 kBox418 g ∨ (Fresh.Pinch.InBox 512 kBox419 g ∨ (Fresh.Pinch.InBox 512 kBox420 g ∨
(Fresh.Pinch.InBox 512 kBox421 g ∨ (Fresh.Pinch.InBox 512 kBox422 g ∨ (Fresh.Pinch.InBox 512 kBox423 g ∨
(Fresh.Pinch.InBox 512 kBox424 g ∨ (Fresh.Pinch.InBox 512 kBox425 g ∨ (Fresh.Pinch.InBox 512 kBox426 g ∨
(Fresh.Pinch.InBox 512 kBox427 g ∨ (Fresh.Pinch.InBox 512 kBox428 g ∨ (Fresh.Pinch.InBox 512 kBox429 g ∨
(Fresh.Pinch.InBox 512 kBox430 g ∨ (Fresh.Pinch.InBox 512 kBox431 g ∨ (Fresh.Pinch.InBox 512 kBox432 g ∨
(Fresh.Pinch.InBox 512 kBox433 g ∨ (Fresh.Pinch.InBox 512 kBox434 g ∨ (Fresh.Pinch.InBox 512 kBox435 g ∨
(Fresh.Pinch.InBox 512 kBox436 g ∨ (Fresh.Pinch.InBox 512 kBox437 g ∨ (Fresh.Pinch.InBox 512 kBox438 g ∨
(Fresh.Pinch.InBox 512 kBox439 g ∨ (Fresh.Pinch.InBox 512 kBox440 g ∨ (Fresh.Pinch.InBox 512 kBox441 g ∨
(Fresh.Pinch.InBox 512 kBox442 g ∨ (Fresh.Pinch.InBox 512 kBox443 g ∨ (Fresh.Pinch.InBox 512 kBox444 g ∨
(Fresh.Pinch.InBox 512 kBox445 g ∨ (Fresh.Pinch.InBox 512 kBox446 g ∨ (Fresh.Pinch.InBox 512 kBox447 g ∨
(Fresh.Pinch.InBox 512 kBox448 g ∨ (Fresh.Pinch.InBox 512 kBox449 g ∨ (Fresh.Pinch.InBox 512 kBox450 g ∨
(Fresh.Pinch.InBox 512 kBox451 g ∨ (Fresh.Pinch.InBox 512 kBox452 g ∨ (Fresh.Pinch.InBox 512 kBox453 g ∨
(Fresh.Pinch.InBox 512 kBox454 g ∨ (Fresh.Pinch.InBox 512 kBox455 g ∨ (Fresh.Pinch.InBox 512 kBox456 g ∨
(Fresh.Pinch.InBox 512 kBox457 g ∨ (Fresh.Pinch.InBox 512 kBox458 g ∨ (Fresh.Pinch.InBox 512 kBox459 g ∨
(Fresh.Pinch.InBox 512 kBox460 g ∨ (Fresh.Pinch.InBox 512 kBox461 g ∨ (Fresh.Pinch.InBox 512 kBox462 g ∨
(Fresh.Pinch.InBox 512 kBox463 g ∨ (Fresh.Pinch.InBox 512 kBox464 g ∨ (Fresh.Pinch.InBox 512 kBox465 g ∨
(Fresh.Pinch.InBox 512 kBox466 g ∨ (Fresh.Pinch.InBox 512 kBox467 g ∨ (Fresh.Pinch.InBox 512 kBox468 g ∨
(Fresh.Pinch.InBox 512 kBox469 g ∨ (Fresh.Pinch.InBox 512 kBox470 g ∨ (Fresh.Pinch.InBox 512 kBox471 g ∨
(Fresh.Pinch.InBox 512 kBox472 g ∨ (Fresh.Pinch.InBox 512 kBox473 g ∨ (Fresh.Pinch.InBox 512 kBox474 g ∨
(Fresh.Pinch.InBox 512 kBox475 g ∨ (Fresh.Pinch.InBox 512 kBox476 g ∨ (Fresh.Pinch.InBox 512 kBox477 g ∨
(Fresh.Pinch.InBox 512 kBox478 g ∨ Fresh.Pinch.InBox 512 kBox479
g))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
∨ ((Fresh.Pinch.InBox 512 kBox480 g ∨ (Fresh.Pinch.InBox 512 kBox481 g ∨ (Fresh.Pinch.InBox 512 kBox486
g ∨ (Fresh.Pinch.InBox 512 kBox487 g ∨ (Fresh.Pinch.InBox 512 kBox488 g ∨ (Fresh.Pinch.InBox 512 kBox489
g ∨ (Fresh.Pinch.InBox 512 kBox490 g ∨ (Fresh.Pinch.InBox 512 kBox491 g ∨ (Fresh.Pinch.InBox 512 kBox496
g ∨ Fresh.Pinch.InBox 512 kBox497 g))))))))) ∨ (Fresh.Pinch.InBox 512 kBox482 g ∨ (Fresh.Pinch.InBox 512
kBox483 g ∨ (Fresh.Pinch.InBox 512 kBox484 g ∨ (Fresh.Pinch.InBox 512 kBox485 g ∨ (Fresh.Pinch.InBox 512
kBox492 g ∨ (Fresh.Pinch.InBox 512 kBox493 g ∨ (Fresh.Pinch.InBox 512 kBox494 g ∨ (Fresh.Pinch.InBox 512
kBox495 g ∨ (Fresh.Pinch.InBox 512 kBox498 g ∨ (Fresh.Pinch.InBox 512 kBox499 g ∨ (Fresh.Pinch.InBox 512
kBox500 g ∨ (Fresh.Pinch.InBox 512 kBox501 g ∨ (Fresh.Pinch.InBox 512 kBox502 g ∨ (Fresh.Pinch.InBox 512
kBox503 g ∨ (Fresh.Pinch.InBox 512 kBox504 g ∨ (Fresh.Pinch.InBox 512 kBox505 g ∨ (Fresh.Pinch.InBox 512
kBox506 g ∨ (Fresh.Pinch.InBox 512 kBox507 g ∨ (Fresh.Pinch.InBox 512 kBox508 g ∨ Fresh.Pinch.InBox 512
kBox509 g)))))))))))))))))))))))))

set_option maxRecDepth 800000 in
/-- **The off-plane tranche's 509-box covering** (verbatim hypothesis of
`bandCertData6_offplane_slice`). -/
def OffBoxes (g : Fin 7 → ℝ) : Prop :=
  (((∀ i, offBox1Lo i ≤ g i ∧ g i ≤ offBox1Hi i) ∨ ((∀ i, offBox2Lo i ≤ g i ∧ g i ≤ offBox2Hi i) ∨ ((∀ i,
offBox3Lo i ≤ g i ∧ g i ≤ offBox3Hi i) ∨ ((∀ i, offBox4Lo i ≤ g i ∧ g i ≤ offBox4Hi i) ∨ ((∀ i,
offBox5Lo i ≤ g i ∧ g i ≤ offBox5Hi i) ∨ ((∀ i, offBox6Lo i ≤ g i ∧ g i ≤ offBox6Hi i) ∨ ((∀ i,
offBox7Lo i ≤ g i ∧ g i ≤ offBox7Hi i) ∨ ((∀ i, offBox8Lo i ≤ g i ∧ g i ≤ offBox8Hi i) ∨ ((∀ i,
offBox9Lo i ≤ g i ∧ g i ≤ offBox9Hi i) ∨ ((∀ i, offBox10Lo i ≤ g i ∧ g i ≤ offBox10Hi i) ∨ ((∀ i,
offBox11Lo i ≤ g i ∧ g i ≤ offBox11Hi i) ∨ ((∀ i, offBox12Lo i ≤ g i ∧ g i ≤ offBox12Hi i) ∨ ((∀ i,
offBox13Lo i ≤ g i ∧ g i ≤ offBox13Hi i) ∨ ((∀ i, offBox14Lo i ≤ g i ∧ g i ≤ offBox14Hi i) ∨ ((∀ i,
offBox15Lo i ≤ g i ∧ g i ≤ offBox15Hi i) ∨ ((∀ i, offBox16Lo i ≤ g i ∧ g i ≤ offBox16Hi i) ∨ ((∀ i,
offBox17Lo i ≤ g i ∧ g i ≤ offBox17Hi i) ∨ ((∀ i, offBox18Lo i ≤ g i ∧ g i ≤ offBox18Hi i) ∨ ((∀ i,
offBox19Lo i ≤ g i ∧ g i ≤ offBox19Hi i) ∨ ((∀ i, offBox20Lo i ≤ g i ∧ g i ≤ offBox20Hi i) ∨ ((∀ i,
offBox21Lo i ≤ g i ∧ g i ≤ offBox21Hi i) ∨ ((∀ i, offBox22Lo i ≤ g i ∧ g i ≤ offBox22Hi i) ∨ ((∀ i,
offBox23Lo i ≤ g i ∧ g i ≤ offBox23Hi i) ∨ ((∀ i, offBox24Lo i ≤ g i ∧ g i ≤ offBox24Hi i) ∨ ((∀ i,
offBox25Lo i ≤ g i ∧ g i ≤ offBox25Hi i) ∨ ((∀ i, offBox26Lo i ≤ g i ∧ g i ≤ offBox26Hi i) ∨ ((∀ i,
offBox27Lo i ≤ g i ∧ g i ≤ offBox27Hi i) ∨ ((∀ i, offBox28Lo i ≤ g i ∧ g i ≤ offBox28Hi i) ∨ ((∀ i,
offBox29Lo i ≤ g i ∧ g i ≤ offBox29Hi i) ∨ ((∀ i, offBox30Lo i ≤ g i ∧ g i ≤ offBox30Hi i) ∨ ((∀ i,
offBox31Lo i ≤ g i ∧ g i ≤ offBox31Hi i) ∨ ((∀ i, offBox32Lo i ≤ g i ∧ g i ≤ offBox32Hi i) ∨ ((∀ i,
offBox33Lo i ≤ g i ∧ g i ≤ offBox33Hi i) ∨ ((∀ i, offBox34Lo i ≤ g i ∧ g i ≤ offBox34Hi i) ∨ ((∀ i,
offBox35Lo i ≤ g i ∧ g i ≤ offBox35Hi i) ∨ ((∀ i, offBox36Lo i ≤ g i ∧ g i ≤ offBox36Hi i) ∨ ((∀ i,
offBox37Lo i ≤ g i ∧ g i ≤ offBox37Hi i) ∨ ((∀ i, offBox38Lo i ≤ g i ∧ g i ≤ offBox38Hi i) ∨ ((∀ i,
offBox39Lo i ≤ g i ∧ g i ≤ offBox39Hi i) ∨ ((∀ i, offBox40Lo i ≤ g i ∧ g i ≤ offBox40Hi i) ∨ ((∀ i,
offBox41Lo i ≤ g i ∧ g i ≤ offBox41Hi i) ∨ ((∀ i, offBox42Lo i ≤ g i ∧ g i ≤ offBox42Hi i) ∨ ((∀ i,
offBox43Lo i ≤ g i ∧ g i ≤ offBox43Hi i) ∨ ((∀ i, offBox44Lo i ≤ g i ∧ g i ≤ offBox44Hi i) ∨ ((∀ i,
offBox45Lo i ≤ g i ∧ g i ≤ offBox45Hi i) ∨ ((∀ i, offBox46Lo i ≤ g i ∧ g i ≤ offBox46Hi i) ∨ ((∀ i,
offBox47Lo i ≤ g i ∧ g i ≤ offBox47Hi i) ∨ ((∀ i, offBox48Lo i ≤ g i ∧ g i ≤ offBox48Hi i) ∨ ((∀ i,
offBox49Lo i ≤ g i ∧ g i ≤ offBox49Hi i) ∨ ((∀ i, offBox50Lo i ≤ g i ∧ g i ≤ offBox50Hi i) ∨ ((∀ i,
offBox51Lo i ≤ g i ∧ g i ≤ offBox51Hi i) ∨ ((∀ i, offBox52Lo i ≤ g i ∧ g i ≤ offBox52Hi i) ∨ ((∀ i,
offBox53Lo i ≤ g i ∧ g i ≤ offBox53Hi i) ∨ ((∀ i, offBox54Lo i ≤ g i ∧ g i ≤ offBox54Hi i) ∨ ((∀ i,
offBox55Lo i ≤ g i ∧ g i ≤ offBox55Hi i) ∨ ((∀ i, offBox56Lo i ≤ g i ∧ g i ≤ offBox56Hi i) ∨ ((∀ i,
offBox57Lo i ≤ g i ∧ g i ≤ offBox57Hi i) ∨ ((∀ i, offBox58Lo i ≤ g i ∧ g i ≤ offBox58Hi i) ∨ ((∀ i,
offBox59Lo i ≤ g i ∧ g i ≤ offBox59Hi i) ∨ ((∀ i, offBox60Lo i ≤ g i ∧ g i ≤ offBox60Hi i) ∨ ((∀ i,
offBox61Lo i ≤ g i ∧ g i ≤ offBox61Hi i) ∨ ((∀ i, offBox62Lo i ≤ g i ∧ g i ≤ offBox62Hi i) ∨ ((∀ i,
offBox63Lo i ≤ g i ∧ g i ≤ offBox63Hi i) ∨ ((∀ i, offBox64Lo i ≤ g i ∧ g i ≤ offBox64Hi i) ∨ ((∀ i,
offBox65Lo i ≤ g i ∧ g i ≤ offBox65Hi i) ∨ ((∀ i, offBox66Lo i ≤ g i ∧ g i ≤ offBox66Hi i) ∨ ((∀ i,
offBox67Lo i ≤ g i ∧ g i ≤ offBox67Hi i) ∨ ((∀ i, offBox68Lo i ≤ g i ∧ g i ≤ offBox68Hi i) ∨ ((∀ i,
offBox69Lo i ≤ g i ∧ g i ≤ offBox69Hi i) ∨ ((∀ i, offBox70Lo i ≤ g i ∧ g i ≤ offBox70Hi i) ∨ ((∀ i,
offBox71Lo i ≤ g i ∧ g i ≤ offBox71Hi i) ∨ ((∀ i, offBox72Lo i ≤ g i ∧ g i ≤ offBox72Hi i) ∨ ((∀ i,
offBox73Lo i ≤ g i ∧ g i ≤ offBox73Hi i) ∨ ((∀ i, offBox74Lo i ≤ g i ∧ g i ≤ offBox74Hi i) ∨ ((∀ i,
offBox75Lo i ≤ g i ∧ g i ≤ offBox75Hi i) ∨ ((∀ i, offBox76Lo i ≤ g i ∧ g i ≤ offBox76Hi i) ∨ ((∀ i,
offBox77Lo i ≤ g i ∧ g i ≤ offBox77Hi i) ∨ ((∀ i, offBox78Lo i ≤ g i ∧ g i ≤ offBox78Hi i) ∨ ((∀ i,
offBox79Lo i ≤ g i ∧ g i ≤ offBox79Hi i) ∨ ((∀ i, offBox80Lo i ≤ g i ∧ g i ≤ offBox80Hi i) ∨ ((∀ i,
offBox81Lo i ≤ g i ∧ g i ≤ offBox81Hi i) ∨ ((∀ i, offBox82Lo i ≤ g i ∧ g i ≤ offBox82Hi i) ∨ ((∀ i,
offBox83Lo i ≤ g i ∧ g i ≤ offBox83Hi i) ∨ ((∀ i, offBox84Lo i ≤ g i ∧ g i ≤ offBox84Hi i) ∨ ((∀ i,
offBox85Lo i ≤ g i ∧ g i ≤ offBox85Hi i) ∨ ((∀ i, offBox86Lo i ≤ g i ∧ g i ≤ offBox86Hi i) ∨ ((∀ i,
offBox87Lo i ≤ g i ∧ g i ≤ offBox87Hi i) ∨ ((∀ i, offBox88Lo i ≤ g i ∧ g i ≤ offBox88Hi i) ∨ ((∀ i,
offBox89Lo i ≤ g i ∧ g i ≤ offBox89Hi i) ∨ ((∀ i, offBox90Lo i ≤ g i ∧ g i ≤ offBox90Hi i) ∨ ((∀ i,
offBox91Lo i ≤ g i ∧ g i ≤ offBox91Hi i) ∨ ((∀ i, offBox92Lo i ≤ g i ∧ g i ≤ offBox92Hi i) ∨ ((∀ i,
offBox93Lo i ≤ g i ∧ g i ≤ offBox93Hi i) ∨ ((∀ i, offBox94Lo i ≤ g i ∧ g i ≤ offBox94Hi i) ∨ ((∀ i,
offBox95Lo i ≤ g i ∧ g i ≤ offBox95Hi i) ∨ ((∀ i, offBox96Lo i ≤ g i ∧ g i ≤ offBox96Hi i) ∨ ((∀ i,
offBox97Lo i ≤ g i ∧ g i ≤ offBox97Hi i) ∨ ((∀ i, offBox98Lo i ≤ g i ∧ g i ≤ offBox98Hi i) ∨ ((∀ i,
offBox99Lo i ≤ g i ∧ g i ≤ offBox99Hi i) ∨ ((∀ i, offBox100Lo i ≤ g i ∧ g i ≤ offBox100Hi i) ∨ ((∀ i,
offBox101Lo i ≤ g i ∧ g i ≤ offBox101Hi i) ∨ ((∀ i, offBox102Lo i ≤ g i ∧ g i ≤ offBox102Hi i) ∨ ((∀ i,
offBox103Lo i ≤ g i ∧ g i ≤ offBox103Hi i) ∨ ((∀ i, offBox104Lo i ≤ g i ∧ g i ≤ offBox104Hi i) ∨ ((∀ i,
offBox105Lo i ≤ g i ∧ g i ≤ offBox105Hi i) ∨ ((∀ i, offBox106Lo i ≤ g i ∧ g i ≤ offBox106Hi i) ∨ ((∀ i,
offBox107Lo i ≤ g i ∧ g i ≤ offBox107Hi i) ∨ ((∀ i, offBox108Lo i ≤ g i ∧ g i ≤ offBox108Hi i) ∨ ((∀ i,
offBox109Lo i ≤ g i ∧ g i ≤ offBox109Hi i) ∨ ((∀ i, offBox110Lo i ≤ g i ∧ g i ≤ offBox110Hi i) ∨ ((∀ i,
offBox111Lo i ≤ g i ∧ g i ≤ offBox111Hi i) ∨ ((∀ i, offBox112Lo i ≤ g i ∧ g i ≤ offBox112Hi i) ∨ ((∀ i,
offBox113Lo i ≤ g i ∧ g i ≤ offBox113Hi i) ∨ ((∀ i, offBox114Lo i ≤ g i ∧ g i ≤ offBox114Hi i) ∨ ((∀ i,
offBox115Lo i ≤ g i ∧ g i ≤ offBox115Hi i) ∨ ((∀ i, offBox116Lo i ≤ g i ∧ g i ≤ offBox116Hi i) ∨ ((∀ i,
offBox117Lo i ≤ g i ∧ g i ≤ offBox117Hi i) ∨ ((∀ i, offBox118Lo i ≤ g i ∧ g i ≤ offBox118Hi i) ∨ ((∀ i,
offBox119Lo i ≤ g i ∧ g i ≤ offBox119Hi i) ∨ ((∀ i, offBox120Lo i ≤ g i ∧ g i ≤ offBox120Hi i) ∨ ((∀ i,
offBox121Lo i ≤ g i ∧ g i ≤ offBox121Hi i) ∨ ((∀ i, offBox122Lo i ≤ g i ∧ g i ≤ offBox122Hi i) ∨ ((∀ i,
offBox123Lo i ≤ g i ∧ g i ≤ offBox123Hi i) ∨ ((∀ i, offBox124Lo i ≤ g i ∧ g i ≤ offBox124Hi i) ∨ ((∀ i,
offBox125Lo i ≤ g i ∧ g i ≤ offBox125Hi i) ∨ ((∀ i, offBox126Lo i ≤ g i ∧ g i ≤ offBox126Hi i) ∨ ((∀ i,
offBox127Lo i ≤ g i ∧ g i ≤ offBox127Hi i) ∨ (∀ i, offBox128Lo i ≤ g i ∧ g i ≤ offBox128Hi
i))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
∨ (((∀ i, offBox129Lo i ≤ g i ∧ g i ≤ offBox129Hi i) ∨ ((∀ i, offBox130Lo i ≤ g i ∧ g i ≤ offBox130Hi i)
∨ ((∀ i, offBox131Lo i ≤ g i ∧ g i ≤ offBox131Hi i) ∨ ((∀ i, offBox132Lo i ≤ g i ∧ g i ≤ offBox132Hi i)
∨ ((∀ i, offBox133Lo i ≤ g i ∧ g i ≤ offBox133Hi i) ∨ ((∀ i, offBox134Lo i ≤ g i ∧ g i ≤ offBox134Hi i)
∨ ((∀ i, offBox135Lo i ≤ g i ∧ g i ≤ offBox135Hi i) ∨ ((∀ i, offBox136Lo i ≤ g i ∧ g i ≤ offBox136Hi i)
∨ ((∀ i, offBox137Lo i ≤ g i ∧ g i ≤ offBox137Hi i) ∨ ((∀ i, offBox138Lo i ≤ g i ∧ g i ≤ offBox138Hi i)
∨ ((∀ i, offBox139Lo i ≤ g i ∧ g i ≤ offBox139Hi i) ∨ ((∀ i, offBox140Lo i ≤ g i ∧ g i ≤ offBox140Hi i)
∨ ((∀ i, offBox141Lo i ≤ g i ∧ g i ≤ offBox141Hi i) ∨ ((∀ i, offBox142Lo i ≤ g i ∧ g i ≤ offBox142Hi i)
∨ ((∀ i, offBox143Lo i ≤ g i ∧ g i ≤ offBox143Hi i) ∨ ((∀ i, offBox144Lo i ≤ g i ∧ g i ≤ offBox144Hi i)
∨ ((∀ i, offBox145Lo i ≤ g i ∧ g i ≤ offBox145Hi i) ∨ ((∀ i, offBox146Lo i ≤ g i ∧ g i ≤ offBox146Hi i)
∨ ((∀ i, offBox147Lo i ≤ g i ∧ g i ≤ offBox147Hi i) ∨ ((∀ i, offBox148Lo i ≤ g i ∧ g i ≤ offBox148Hi i)
∨ ((∀ i, offBox149Lo i ≤ g i ∧ g i ≤ offBox149Hi i) ∨ ((∀ i, offBox150Lo i ≤ g i ∧ g i ≤ offBox150Hi i)
∨ ((∀ i, offBox151Lo i ≤ g i ∧ g i ≤ offBox151Hi i) ∨ ((∀ i, offBox152Lo i ≤ g i ∧ g i ≤ offBox152Hi i)
∨ ((∀ i, offBox153Lo i ≤ g i ∧ g i ≤ offBox153Hi i) ∨ ((∀ i, offBox154Lo i ≤ g i ∧ g i ≤ offBox154Hi i)
∨ ((∀ i, offBox155Lo i ≤ g i ∧ g i ≤ offBox155Hi i) ∨ ((∀ i, offBox156Lo i ≤ g i ∧ g i ≤ offBox156Hi i)
∨ ((∀ i, offBox157Lo i ≤ g i ∧ g i ≤ offBox157Hi i) ∨ ((∀ i, offBox158Lo i ≤ g i ∧ g i ≤ offBox158Hi i)
∨ ((∀ i, offBox159Lo i ≤ g i ∧ g i ≤ offBox159Hi i) ∨ ((∀ i, offBox160Lo i ≤ g i ∧ g i ≤ offBox160Hi i)
∨ ((∀ i, offBox161Lo i ≤ g i ∧ g i ≤ offBox161Hi i) ∨ ((∀ i, offBox162Lo i ≤ g i ∧ g i ≤ offBox162Hi i)
∨ ((∀ i, offBox163Lo i ≤ g i ∧ g i ≤ offBox163Hi i) ∨ ((∀ i, offBox164Lo i ≤ g i ∧ g i ≤ offBox164Hi i)
∨ ((∀ i, offBox165Lo i ≤ g i ∧ g i ≤ offBox165Hi i) ∨ ((∀ i, offBox166Lo i ≤ g i ∧ g i ≤ offBox166Hi i)
∨ ((∀ i, offBox167Lo i ≤ g i ∧ g i ≤ offBox167Hi i) ∨ ((∀ i, offBox168Lo i ≤ g i ∧ g i ≤ offBox168Hi i)
∨ ((∀ i, offBox169Lo i ≤ g i ∧ g i ≤ offBox169Hi i) ∨ ((∀ i, offBox170Lo i ≤ g i ∧ g i ≤ offBox170Hi i)
∨ ((∀ i, offBox171Lo i ≤ g i ∧ g i ≤ offBox171Hi i) ∨ ((∀ i, offBox172Lo i ≤ g i ∧ g i ≤ offBox172Hi i)
∨ ((∀ i, offBox173Lo i ≤ g i ∧ g i ≤ offBox173Hi i) ∨ ((∀ i, offBox174Lo i ≤ g i ∧ g i ≤ offBox174Hi i)
∨ ((∀ i, offBox175Lo i ≤ g i ∧ g i ≤ offBox175Hi i) ∨ ((∀ i, offBox176Lo i ≤ g i ∧ g i ≤ offBox176Hi i)
∨ ((∀ i, offBox177Lo i ≤ g i ∧ g i ≤ offBox177Hi i) ∨ ((∀ i, offBox178Lo i ≤ g i ∧ g i ≤ offBox178Hi i)
∨ ((∀ i, offBox179Lo i ≤ g i ∧ g i ≤ offBox179Hi i) ∨ ((∀ i, offBox180Lo i ≤ g i ∧ g i ≤ offBox180Hi i)
∨ ((∀ i, offBox181Lo i ≤ g i ∧ g i ≤ offBox181Hi i) ∨ ((∀ i, offBox182Lo i ≤ g i ∧ g i ≤ offBox182Hi i)
∨ ((∀ i, offBox183Lo i ≤ g i ∧ g i ≤ offBox183Hi i) ∨ ((∀ i, offBox184Lo i ≤ g i ∧ g i ≤ offBox184Hi i)
∨ ((∀ i, offBox185Lo i ≤ g i ∧ g i ≤ offBox185Hi i) ∨ ((∀ i, offBox186Lo i ≤ g i ∧ g i ≤ offBox186Hi i)
∨ ((∀ i, offBox187Lo i ≤ g i ∧ g i ≤ offBox187Hi i) ∨ ((∀ i, offBox188Lo i ≤ g i ∧ g i ≤ offBox188Hi i)
∨ ((∀ i, offBox189Lo i ≤ g i ∧ g i ≤ offBox189Hi i) ∨ ((∀ i, offBox190Lo i ≤ g i ∧ g i ≤ offBox190Hi i)
∨ ((∀ i, offBox191Lo i ≤ g i ∧ g i ≤ offBox191Hi i) ∨ ((∀ i, offBox192Lo i ≤ g i ∧ g i ≤ offBox192Hi i)
∨ ((∀ i, offBox193Lo i ≤ g i ∧ g i ≤ offBox193Hi i) ∨ ((∀ i, offBox194Lo i ≤ g i ∧ g i ≤ offBox194Hi i)
∨ ((∀ i, offBox195Lo i ≤ g i ∧ g i ≤ offBox195Hi i) ∨ ((∀ i, offBox196Lo i ≤ g i ∧ g i ≤ offBox196Hi i)
∨ ((∀ i, offBox197Lo i ≤ g i ∧ g i ≤ offBox197Hi i) ∨ ((∀ i, offBox198Lo i ≤ g i ∧ g i ≤ offBox198Hi i)
∨ ((∀ i, offBox199Lo i ≤ g i ∧ g i ≤ offBox199Hi i) ∨ ((∀ i, offBox200Lo i ≤ g i ∧ g i ≤ offBox200Hi i)
∨ ((∀ i, offBox201Lo i ≤ g i ∧ g i ≤ offBox201Hi i) ∨ ((∀ i, offBox202Lo i ≤ g i ∧ g i ≤ offBox202Hi i)
∨ ((∀ i, offBox203Lo i ≤ g i ∧ g i ≤ offBox203Hi i) ∨ ((∀ i, offBox204Lo i ≤ g i ∧ g i ≤ offBox204Hi i)
∨ ((∀ i, offBox205Lo i ≤ g i ∧ g i ≤ offBox205Hi i) ∨ ((∀ i, offBox206Lo i ≤ g i ∧ g i ≤ offBox206Hi i)
∨ ((∀ i, offBox207Lo i ≤ g i ∧ g i ≤ offBox207Hi i) ∨ ((∀ i, offBox208Lo i ≤ g i ∧ g i ≤ offBox208Hi i)
∨ ((∀ i, offBox209Lo i ≤ g i ∧ g i ≤ offBox209Hi i) ∨ ((∀ i, offBox210Lo i ≤ g i ∧ g i ≤ offBox210Hi i)
∨ ((∀ i, offBox211Lo i ≤ g i ∧ g i ≤ offBox211Hi i) ∨ ((∀ i, offBox212Lo i ≤ g i ∧ g i ≤ offBox212Hi i)
∨ ((∀ i, offBox213Lo i ≤ g i ∧ g i ≤ offBox213Hi i) ∨ ((∀ i, offBox214Lo i ≤ g i ∧ g i ≤ offBox214Hi i)
∨ ((∀ i, offBox215Lo i ≤ g i ∧ g i ≤ offBox215Hi i) ∨ ((∀ i, offBox216Lo i ≤ g i ∧ g i ≤ offBox216Hi i)
∨ ((∀ i, offBox217Lo i ≤ g i ∧ g i ≤ offBox217Hi i) ∨ ((∀ i, offBox218Lo i ≤ g i ∧ g i ≤ offBox218Hi i)
∨ ((∀ i, offBox219Lo i ≤ g i ∧ g i ≤ offBox219Hi i) ∨ ((∀ i, offBox220Lo i ≤ g i ∧ g i ≤ offBox220Hi i)
∨ ((∀ i, offBox221Lo i ≤ g i ∧ g i ≤ offBox221Hi i) ∨ ((∀ i, offBox222Lo i ≤ g i ∧ g i ≤ offBox222Hi i)
∨ ((∀ i, offBox223Lo i ≤ g i ∧ g i ≤ offBox223Hi i) ∨ ((∀ i, offBox224Lo i ≤ g i ∧ g i ≤ offBox224Hi i)
∨ ((∀ i, offBox225Lo i ≤ g i ∧ g i ≤ offBox225Hi i) ∨ ((∀ i, offBox226Lo i ≤ g i ∧ g i ≤ offBox226Hi i)
∨ ((∀ i, offBox227Lo i ≤ g i ∧ g i ≤ offBox227Hi i) ∨ ((∀ i, offBox228Lo i ≤ g i ∧ g i ≤ offBox228Hi i)
∨ ((∀ i, offBox229Lo i ≤ g i ∧ g i ≤ offBox229Hi i) ∨ ((∀ i, offBox230Lo i ≤ g i ∧ g i ≤ offBox230Hi i)
∨ ((∀ i, offBox231Lo i ≤ g i ∧ g i ≤ offBox231Hi i) ∨ ((∀ i, offBox232Lo i ≤ g i ∧ g i ≤ offBox232Hi i)
∨ ((∀ i, offBox233Lo i ≤ g i ∧ g i ≤ offBox233Hi i) ∨ ((∀ i, offBox234Lo i ≤ g i ∧ g i ≤ offBox234Hi i)
∨ ((∀ i, offBox235Lo i ≤ g i ∧ g i ≤ offBox235Hi i) ∨ ((∀ i, offBox236Lo i ≤ g i ∧ g i ≤ offBox236Hi i)
∨ ((∀ i, offBox237Lo i ≤ g i ∧ g i ≤ offBox237Hi i) ∨ ((∀ i, offBox238Lo i ≤ g i ∧ g i ≤ offBox238Hi i)
∨ ((∀ i, offBox239Lo i ≤ g i ∧ g i ≤ offBox239Hi i) ∨ ((∀ i, offBox240Lo i ≤ g i ∧ g i ≤ offBox240Hi i)
∨ ((∀ i, offBox241Lo i ≤ g i ∧ g i ≤ offBox241Hi i) ∨ ((∀ i, offBox242Lo i ≤ g i ∧ g i ≤ offBox242Hi i)
∨ ((∀ i, offBox243Lo i ≤ g i ∧ g i ≤ offBox243Hi i) ∨ ((∀ i, offBox244Lo i ≤ g i ∧ g i ≤ offBox244Hi i)
∨ ((∀ i, offBox245Lo i ≤ g i ∧ g i ≤ offBox245Hi i) ∨ ((∀ i, offBox246Lo i ≤ g i ∧ g i ≤ offBox246Hi i)
∨ ((∀ i, offBox247Lo i ≤ g i ∧ g i ≤ offBox247Hi i) ∨ ((∀ i, offBox248Lo i ≤ g i ∧ g i ≤ offBox248Hi i)
∨ ((∀ i, offBox249Lo i ≤ g i ∧ g i ≤ offBox249Hi i) ∨ ((∀ i, offBox250Lo i ≤ g i ∧ g i ≤ offBox250Hi i)
∨ ((∀ i, offBox251Lo i ≤ g i ∧ g i ≤ offBox251Hi i) ∨ ((∀ i, offBox252Lo i ≤ g i ∧ g i ≤ offBox252Hi i)
∨ ((∀ i, offBox253Lo i ≤ g i ∧ g i ≤ offBox253Hi i) ∨ ((∀ i, offBox254Lo i ≤ g i ∧ g i ≤ offBox254Hi i)
∨ ((∀ i, offBox255Lo i ≤ g i ∧ g i ≤ offBox255Hi i) ∨ (∀ i, offBox256Lo i ≤ g i ∧ g i ≤ offBox256Hi
i))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
∨ (((∀ i, offBox257Lo i ≤ g i ∧ g i ≤ offBox257Hi i) ∨ ((∀ i, offBox258Lo i ≤ g i ∧ g i ≤ offBox258Hi i)
∨ ((∀ i, offBox259Lo i ≤ g i ∧ g i ≤ offBox259Hi i) ∨ ((∀ i, offBox260Lo i ≤ g i ∧ g i ≤ offBox260Hi i)
∨ ((∀ i, offBox261Lo i ≤ g i ∧ g i ≤ offBox261Hi i) ∨ ((∀ i, offBox262Lo i ≤ g i ∧ g i ≤ offBox262Hi i)
∨ ((∀ i, offBox263Lo i ≤ g i ∧ g i ≤ offBox263Hi i) ∨ ((∀ i, offBox264Lo i ≤ g i ∧ g i ≤ offBox264Hi i)
∨ ((∀ i, offBox265Lo i ≤ g i ∧ g i ≤ offBox265Hi i) ∨ ((∀ i, offBox266Lo i ≤ g i ∧ g i ≤ offBox266Hi i)
∨ ((∀ i, offBox267Lo i ≤ g i ∧ g i ≤ offBox267Hi i) ∨ ((∀ i, offBox268Lo i ≤ g i ∧ g i ≤ offBox268Hi i)
∨ ((∀ i, offBox269Lo i ≤ g i ∧ g i ≤ offBox269Hi i) ∨ ((∀ i, offBox270Lo i ≤ g i ∧ g i ≤ offBox270Hi i)
∨ ((∀ i, offBox271Lo i ≤ g i ∧ g i ≤ offBox271Hi i) ∨ ((∀ i, offBox272Lo i ≤ g i ∧ g i ≤ offBox272Hi i)
∨ ((∀ i, offBox273Lo i ≤ g i ∧ g i ≤ offBox273Hi i) ∨ ((∀ i, offBox274Lo i ≤ g i ∧ g i ≤ offBox274Hi i)
∨ ((∀ i, offBox275Lo i ≤ g i ∧ g i ≤ offBox275Hi i) ∨ ((∀ i, offBox276Lo i ≤ g i ∧ g i ≤ offBox276Hi i)
∨ ((∀ i, offBox277Lo i ≤ g i ∧ g i ≤ offBox277Hi i) ∨ ((∀ i, offBox278Lo i ≤ g i ∧ g i ≤ offBox278Hi i)
∨ ((∀ i, offBox279Lo i ≤ g i ∧ g i ≤ offBox279Hi i) ∨ ((∀ i, offBox280Lo i ≤ g i ∧ g i ≤ offBox280Hi i)
∨ ((∀ i, offBox281Lo i ≤ g i ∧ g i ≤ offBox281Hi i) ∨ ((∀ i, offBox282Lo i ≤ g i ∧ g i ≤ offBox282Hi i)
∨ ((∀ i, offBox283Lo i ≤ g i ∧ g i ≤ offBox283Hi i) ∨ ((∀ i, offBox284Lo i ≤ g i ∧ g i ≤ offBox284Hi i)
∨ ((∀ i, offBox285Lo i ≤ g i ∧ g i ≤ offBox285Hi i) ∨ ((∀ i, offBox286Lo i ≤ g i ∧ g i ≤ offBox286Hi i)
∨ ((∀ i, offBox287Lo i ≤ g i ∧ g i ≤ offBox287Hi i) ∨ ((∀ i, offBox288Lo i ≤ g i ∧ g i ≤ offBox288Hi i)
∨ ((∀ i, offBox289Lo i ≤ g i ∧ g i ≤ offBox289Hi i) ∨ ((∀ i, offBox290Lo i ≤ g i ∧ g i ≤ offBox290Hi i)
∨ ((∀ i, offBox291Lo i ≤ g i ∧ g i ≤ offBox291Hi i) ∨ ((∀ i, offBox292Lo i ≤ g i ∧ g i ≤ offBox292Hi i)
∨ ((∀ i, offBox293Lo i ≤ g i ∧ g i ≤ offBox293Hi i) ∨ ((∀ i, offBox294Lo i ≤ g i ∧ g i ≤ offBox294Hi i)
∨ ((∀ i, offBox295Lo i ≤ g i ∧ g i ≤ offBox295Hi i) ∨ ((∀ i, offBox296Lo i ≤ g i ∧ g i ≤ offBox296Hi i)
∨ ((∀ i, offBox297Lo i ≤ g i ∧ g i ≤ offBox297Hi i) ∨ ((∀ i, offBox298Lo i ≤ g i ∧ g i ≤ offBox298Hi i)
∨ ((∀ i, offBox299Lo i ≤ g i ∧ g i ≤ offBox299Hi i) ∨ ((∀ i, offBox300Lo i ≤ g i ∧ g i ≤ offBox300Hi i)
∨ ((∀ i, offBox301Lo i ≤ g i ∧ g i ≤ offBox301Hi i) ∨ ((∀ i, offBox302Lo i ≤ g i ∧ g i ≤ offBox302Hi i)
∨ ((∀ i, offBox303Lo i ≤ g i ∧ g i ≤ offBox303Hi i) ∨ ((∀ i, offBox304Lo i ≤ g i ∧ g i ≤ offBox304Hi i)
∨ ((∀ i, offBox305Lo i ≤ g i ∧ g i ≤ offBox305Hi i) ∨ ((∀ i, offBox306Lo i ≤ g i ∧ g i ≤ offBox306Hi i)
∨ ((∀ i, offBox307Lo i ≤ g i ∧ g i ≤ offBox307Hi i) ∨ ((∀ i, offBox308Lo i ≤ g i ∧ g i ≤ offBox308Hi i)
∨ ((∀ i, offBox309Lo i ≤ g i ∧ g i ≤ offBox309Hi i) ∨ ((∀ i, offBox310Lo i ≤ g i ∧ g i ≤ offBox310Hi i)
∨ ((∀ i, offBox311Lo i ≤ g i ∧ g i ≤ offBox311Hi i) ∨ ((∀ i, offBox312Lo i ≤ g i ∧ g i ≤ offBox312Hi i)
∨ ((∀ i, offBox313Lo i ≤ g i ∧ g i ≤ offBox313Hi i) ∨ ((∀ i, offBox314Lo i ≤ g i ∧ g i ≤ offBox314Hi i)
∨ ((∀ i, offBox315Lo i ≤ g i ∧ g i ≤ offBox315Hi i) ∨ ((∀ i, offBox316Lo i ≤ g i ∧ g i ≤ offBox316Hi i)
∨ ((∀ i, offBox317Lo i ≤ g i ∧ g i ≤ offBox317Hi i) ∨ ((∀ i, offBox318Lo i ≤ g i ∧ g i ≤ offBox318Hi i)
∨ ((∀ i, offBox319Lo i ≤ g i ∧ g i ≤ offBox319Hi i) ∨ ((∀ i, offBox320Lo i ≤ g i ∧ g i ≤ offBox320Hi i)
∨ ((∀ i, offBox321Lo i ≤ g i ∧ g i ≤ offBox321Hi i) ∨ ((∀ i, offBox322Lo i ≤ g i ∧ g i ≤ offBox322Hi i)
∨ ((∀ i, offBox323Lo i ≤ g i ∧ g i ≤ offBox323Hi i) ∨ ((∀ i, offBox324Lo i ≤ g i ∧ g i ≤ offBox324Hi i)
∨ ((∀ i, offBox325Lo i ≤ g i ∧ g i ≤ offBox325Hi i) ∨ ((∀ i, offBox326Lo i ≤ g i ∧ g i ≤ offBox326Hi i)
∨ ((∀ i, offBox327Lo i ≤ g i ∧ g i ≤ offBox327Hi i) ∨ ((∀ i, offBox328Lo i ≤ g i ∧ g i ≤ offBox328Hi i)
∨ ((∀ i, offBox329Lo i ≤ g i ∧ g i ≤ offBox329Hi i) ∨ ((∀ i, offBox330Lo i ≤ g i ∧ g i ≤ offBox330Hi i)
∨ ((∀ i, offBox331Lo i ≤ g i ∧ g i ≤ offBox331Hi i) ∨ ((∀ i, offBox332Lo i ≤ g i ∧ g i ≤ offBox332Hi i)
∨ ((∀ i, offBox333Lo i ≤ g i ∧ g i ≤ offBox333Hi i) ∨ ((∀ i, offBox334Lo i ≤ g i ∧ g i ≤ offBox334Hi i)
∨ ((∀ i, offBox335Lo i ≤ g i ∧ g i ≤ offBox335Hi i) ∨ ((∀ i, offBox336Lo i ≤ g i ∧ g i ≤ offBox336Hi i)
∨ ((∀ i, offBox337Lo i ≤ g i ∧ g i ≤ offBox337Hi i) ∨ ((∀ i, offBox338Lo i ≤ g i ∧ g i ≤ offBox338Hi i)
∨ ((∀ i, offBox339Lo i ≤ g i ∧ g i ≤ offBox339Hi i) ∨ ((∀ i, offBox340Lo i ≤ g i ∧ g i ≤ offBox340Hi i)
∨ ((∀ i, offBox341Lo i ≤ g i ∧ g i ≤ offBox341Hi i) ∨ ((∀ i, offBox342Lo i ≤ g i ∧ g i ≤ offBox342Hi i)
∨ ((∀ i, offBox343Lo i ≤ g i ∧ g i ≤ offBox343Hi i) ∨ ((∀ i, offBox344Lo i ≤ g i ∧ g i ≤ offBox344Hi i)
∨ ((∀ i, offBox345Lo i ≤ g i ∧ g i ≤ offBox345Hi i) ∨ ((∀ i, offBox346Lo i ≤ g i ∧ g i ≤ offBox346Hi i)
∨ ((∀ i, offBox347Lo i ≤ g i ∧ g i ≤ offBox347Hi i) ∨ ((∀ i, offBox348Lo i ≤ g i ∧ g i ≤ offBox348Hi i)
∨ ((∀ i, offBox349Lo i ≤ g i ∧ g i ≤ offBox349Hi i) ∨ ((∀ i, offBox350Lo i ≤ g i ∧ g i ≤ offBox350Hi i)
∨ ((∀ i, offBox351Lo i ≤ g i ∧ g i ≤ offBox351Hi i) ∨ ((∀ i, offBox352Lo i ≤ g i ∧ g i ≤ offBox352Hi i)
∨ ((∀ i, offBox353Lo i ≤ g i ∧ g i ≤ offBox353Hi i) ∨ ((∀ i, offBox354Lo i ≤ g i ∧ g i ≤ offBox354Hi i)
∨ ((∀ i, offBox355Lo i ≤ g i ∧ g i ≤ offBox355Hi i) ∨ ((∀ i, offBox356Lo i ≤ g i ∧ g i ≤ offBox356Hi i)
∨ ((∀ i, offBox357Lo i ≤ g i ∧ g i ≤ offBox357Hi i) ∨ ((∀ i, offBox358Lo i ≤ g i ∧ g i ≤ offBox358Hi i)
∨ ((∀ i, offBox359Lo i ≤ g i ∧ g i ≤ offBox359Hi i) ∨ ((∀ i, offBox360Lo i ≤ g i ∧ g i ≤ offBox360Hi i)
∨ ((∀ i, offBox361Lo i ≤ g i ∧ g i ≤ offBox361Hi i) ∨ ((∀ i, offBox362Lo i ≤ g i ∧ g i ≤ offBox362Hi i)
∨ ((∀ i, offBox363Lo i ≤ g i ∧ g i ≤ offBox363Hi i) ∨ ((∀ i, offBox364Lo i ≤ g i ∧ g i ≤ offBox364Hi i)
∨ ((∀ i, offBox365Lo i ≤ g i ∧ g i ≤ offBox365Hi i) ∨ ((∀ i, offBox366Lo i ≤ g i ∧ g i ≤ offBox366Hi i)
∨ ((∀ i, offBox367Lo i ≤ g i ∧ g i ≤ offBox367Hi i) ∨ ((∀ i, offBox368Lo i ≤ g i ∧ g i ≤ offBox368Hi i)
∨ ((∀ i, offBox369Lo i ≤ g i ∧ g i ≤ offBox369Hi i) ∨ ((∀ i, offBox370Lo i ≤ g i ∧ g i ≤ offBox370Hi i)
∨ ((∀ i, offBox371Lo i ≤ g i ∧ g i ≤ offBox371Hi i) ∨ ((∀ i, offBox372Lo i ≤ g i ∧ g i ≤ offBox372Hi i)
∨ ((∀ i, offBox373Lo i ≤ g i ∧ g i ≤ offBox373Hi i) ∨ ((∀ i, offBox374Lo i ≤ g i ∧ g i ≤ offBox374Hi i)
∨ ((∀ i, offBox375Lo i ≤ g i ∧ g i ≤ offBox375Hi i) ∨ ((∀ i, offBox376Lo i ≤ g i ∧ g i ≤ offBox376Hi i)
∨ ((∀ i, offBox377Lo i ≤ g i ∧ g i ≤ offBox377Hi i) ∨ ((∀ i, offBox378Lo i ≤ g i ∧ g i ≤ offBox378Hi i)
∨ ((∀ i, offBox379Lo i ≤ g i ∧ g i ≤ offBox379Hi i) ∨ ((∀ i, offBox380Lo i ≤ g i ∧ g i ≤ offBox380Hi i)
∨ ((∀ i, offBox381Lo i ≤ g i ∧ g i ≤ offBox381Hi i) ∨ ((∀ i, offBox382Lo i ≤ g i ∧ g i ≤ offBox382Hi i)
∨ ((∀ i, offBox383Lo i ≤ g i ∧ g i ≤ offBox383Hi i) ∨ (∀ i, offBox384Lo i ≤ g i ∧ g i ≤ offBox384Hi
i))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
∨ ((∀ i, offBox385Lo i ≤ g i ∧ g i ≤ offBox385Hi i) ∨ ((∀ i, offBox386Lo i ≤ g i ∧ g i ≤ offBox386Hi i)
∨ ((∀ i, offBox387Lo i ≤ g i ∧ g i ≤ offBox387Hi i) ∨ ((∀ i, offBox388Lo i ≤ g i ∧ g i ≤ offBox388Hi i)
∨ ((∀ i, offBox389Lo i ≤ g i ∧ g i ≤ offBox389Hi i) ∨ ((∀ i, offBox390Lo i ≤ g i ∧ g i ≤ offBox390Hi i)
∨ ((∀ i, offBox391Lo i ≤ g i ∧ g i ≤ offBox391Hi i) ∨ ((∀ i, offBox392Lo i ≤ g i ∧ g i ≤ offBox392Hi i)
∨ ((∀ i, offBox393Lo i ≤ g i ∧ g i ≤ offBox393Hi i) ∨ ((∀ i, offBox394Lo i ≤ g i ∧ g i ≤ offBox394Hi i)
∨ ((∀ i, offBox395Lo i ≤ g i ∧ g i ≤ offBox395Hi i) ∨ ((∀ i, offBox396Lo i ≤ g i ∧ g i ≤ offBox396Hi i)
∨ ((∀ i, offBox397Lo i ≤ g i ∧ g i ≤ offBox397Hi i) ∨ ((∀ i, offBox398Lo i ≤ g i ∧ g i ≤ offBox398Hi i)
∨ ((∀ i, offBox399Lo i ≤ g i ∧ g i ≤ offBox399Hi i) ∨ ((∀ i, offBox400Lo i ≤ g i ∧ g i ≤ offBox400Hi i)
∨ ((∀ i, offBox401Lo i ≤ g i ∧ g i ≤ offBox401Hi i) ∨ ((∀ i, offBox402Lo i ≤ g i ∧ g i ≤ offBox402Hi i)
∨ ((∀ i, offBox403Lo i ≤ g i ∧ g i ≤ offBox403Hi i) ∨ ((∀ i, offBox404Lo i ≤ g i ∧ g i ≤ offBox404Hi i)
∨ ((∀ i, offBox405Lo i ≤ g i ∧ g i ≤ offBox405Hi i) ∨ ((∀ i, offBox406Lo i ≤ g i ∧ g i ≤ offBox406Hi i)
∨ ((∀ i, offBox407Lo i ≤ g i ∧ g i ≤ offBox407Hi i) ∨ ((∀ i, offBox408Lo i ≤ g i ∧ g i ≤ offBox408Hi i)
∨ ((∀ i, offBox409Lo i ≤ g i ∧ g i ≤ offBox409Hi i) ∨ ((∀ i, offBox410Lo i ≤ g i ∧ g i ≤ offBox410Hi i)
∨ ((∀ i, offBox411Lo i ≤ g i ∧ g i ≤ offBox411Hi i) ∨ ((∀ i, offBox412Lo i ≤ g i ∧ g i ≤ offBox412Hi i)
∨ ((∀ i, offBox413Lo i ≤ g i ∧ g i ≤ offBox413Hi i) ∨ ((∀ i, offBox414Lo i ≤ g i ∧ g i ≤ offBox414Hi i)
∨ ((∀ i, offBox415Lo i ≤ g i ∧ g i ≤ offBox415Hi i) ∨ ((∀ i, offBox416Lo i ≤ g i ∧ g i ≤ offBox416Hi i)
∨ ((∀ i, offBox417Lo i ≤ g i ∧ g i ≤ offBox417Hi i) ∨ ((∀ i, offBox418Lo i ≤ g i ∧ g i ≤ offBox418Hi i)
∨ ((∀ i, offBox419Lo i ≤ g i ∧ g i ≤ offBox419Hi i) ∨ ((∀ i, offBox420Lo i ≤ g i ∧ g i ≤ offBox420Hi i)
∨ ((∀ i, offBox421Lo i ≤ g i ∧ g i ≤ offBox421Hi i) ∨ ((∀ i, offBox422Lo i ≤ g i ∧ g i ≤ offBox422Hi i)
∨ ((∀ i, offBox423Lo i ≤ g i ∧ g i ≤ offBox423Hi i) ∨ ((∀ i, offBox424Lo i ≤ g i ∧ g i ≤ offBox424Hi i)
∨ ((∀ i, offBox425Lo i ≤ g i ∧ g i ≤ offBox425Hi i) ∨ ((∀ i, offBox426Lo i ≤ g i ∧ g i ≤ offBox426Hi i)
∨ ((∀ i, offBox427Lo i ≤ g i ∧ g i ≤ offBox427Hi i) ∨ ((∀ i, offBox428Lo i ≤ g i ∧ g i ≤ offBox428Hi i)
∨ ((∀ i, offBox429Lo i ≤ g i ∧ g i ≤ offBox429Hi i) ∨ ((∀ i, offBox430Lo i ≤ g i ∧ g i ≤ offBox430Hi i)
∨ ((∀ i, offBox431Lo i ≤ g i ∧ g i ≤ offBox431Hi i) ∨ ((∀ i, offBox432Lo i ≤ g i ∧ g i ≤ offBox432Hi i)
∨ ((∀ i, offBox433Lo i ≤ g i ∧ g i ≤ offBox433Hi i) ∨ ((∀ i, offBox434Lo i ≤ g i ∧ g i ≤ offBox434Hi i)
∨ ((∀ i, offBox435Lo i ≤ g i ∧ g i ≤ offBox435Hi i) ∨ ((∀ i, offBox436Lo i ≤ g i ∧ g i ≤ offBox436Hi i)
∨ ((∀ i, offBox437Lo i ≤ g i ∧ g i ≤ offBox437Hi i) ∨ ((∀ i, offBox438Lo i ≤ g i ∧ g i ≤ offBox438Hi i)
∨ ((∀ i, offBox439Lo i ≤ g i ∧ g i ≤ offBox439Hi i) ∨ ((∀ i, offBox440Lo i ≤ g i ∧ g i ≤ offBox440Hi i)
∨ ((∀ i, offBox441Lo i ≤ g i ∧ g i ≤ offBox441Hi i) ∨ ((∀ i, offBox442Lo i ≤ g i ∧ g i ≤ offBox442Hi i)
∨ ((∀ i, offBox443Lo i ≤ g i ∧ g i ≤ offBox443Hi i) ∨ ((∀ i, offBox444Lo i ≤ g i ∧ g i ≤ offBox444Hi i)
∨ ((∀ i, offBox445Lo i ≤ g i ∧ g i ≤ offBox445Hi i) ∨ ((∀ i, offBox446Lo i ≤ g i ∧ g i ≤ offBox446Hi i)
∨ ((∀ i, offBox447Lo i ≤ g i ∧ g i ≤ offBox447Hi i) ∨ ((∀ i, offBox448Lo i ≤ g i ∧ g i ≤ offBox448Hi i)
∨ ((∀ i, offBox449Lo i ≤ g i ∧ g i ≤ offBox449Hi i) ∨ ((∀ i, offBox450Lo i ≤ g i ∧ g i ≤ offBox450Hi i)
∨ ((∀ i, offBox451Lo i ≤ g i ∧ g i ≤ offBox451Hi i) ∨ ((∀ i, offBox452Lo i ≤ g i ∧ g i ≤ offBox452Hi i)
∨ ((∀ i, offBox453Lo i ≤ g i ∧ g i ≤ offBox453Hi i) ∨ ((∀ i, offBox454Lo i ≤ g i ∧ g i ≤ offBox454Hi i)
∨ ((∀ i, offBox455Lo i ≤ g i ∧ g i ≤ offBox455Hi i) ∨ ((∀ i, offBox456Lo i ≤ g i ∧ g i ≤ offBox456Hi i)
∨ ((∀ i, offBox457Lo i ≤ g i ∧ g i ≤ offBox457Hi i) ∨ ((∀ i, offBox458Lo i ≤ g i ∧ g i ≤ offBox458Hi i)
∨ ((∀ i, offBox459Lo i ≤ g i ∧ g i ≤ offBox459Hi i) ∨ ((∀ i, offBox460Lo i ≤ g i ∧ g i ≤ offBox460Hi i)
∨ ((∀ i, offBox461Lo i ≤ g i ∧ g i ≤ offBox461Hi i) ∨ ((∀ i, offBox462Lo i ≤ g i ∧ g i ≤ offBox462Hi i)
∨ ((∀ i, offBox463Lo i ≤ g i ∧ g i ≤ offBox463Hi i) ∨ ((∀ i, offBox464Lo i ≤ g i ∧ g i ≤ offBox464Hi i)
∨ ((∀ i, offBox465Lo i ≤ g i ∧ g i ≤ offBox465Hi i) ∨ ((∀ i, offBox466Lo i ≤ g i ∧ g i ≤ offBox466Hi i)
∨ ((∀ i, offBox467Lo i ≤ g i ∧ g i ≤ offBox467Hi i) ∨ ((∀ i, offBox468Lo i ≤ g i ∧ g i ≤ offBox468Hi i)
∨ ((∀ i, offBox469Lo i ≤ g i ∧ g i ≤ offBox469Hi i) ∨ ((∀ i, offBox470Lo i ≤ g i ∧ g i ≤ offBox470Hi i)
∨ ((∀ i, offBox471Lo i ≤ g i ∧ g i ≤ offBox471Hi i) ∨ ((∀ i, offBox472Lo i ≤ g i ∧ g i ≤ offBox472Hi i)
∨ ((∀ i, offBox473Lo i ≤ g i ∧ g i ≤ offBox473Hi i) ∨ ((∀ i, offBox474Lo i ≤ g i ∧ g i ≤ offBox474Hi i)
∨ ((∀ i, offBox475Lo i ≤ g i ∧ g i ≤ offBox475Hi i) ∨ ((∀ i, offBox476Lo i ≤ g i ∧ g i ≤ offBox476Hi i)
∨ ((∀ i, offBox477Lo i ≤ g i ∧ g i ≤ offBox477Hi i) ∨ ((∀ i, offBox478Lo i ≤ g i ∧ g i ≤ offBox478Hi i)
∨ ((∀ i, offBox479Lo i ≤ g i ∧ g i ≤ offBox479Hi i) ∨ ((∀ i, offBox480Lo i ≤ g i ∧ g i ≤ offBox480Hi i)
∨ ((∀ i, offBox481Lo i ≤ g i ∧ g i ≤ offBox481Hi i) ∨ ((∀ i, offBox482Lo i ≤ g i ∧ g i ≤ offBox482Hi i)
∨ ((∀ i, offBox483Lo i ≤ g i ∧ g i ≤ offBox483Hi i) ∨ ((∀ i, offBox484Lo i ≤ g i ∧ g i ≤ offBox484Hi i)
∨ ((∀ i, offBox485Lo i ≤ g i ∧ g i ≤ offBox485Hi i) ∨ ((∀ i, offBox486Lo i ≤ g i ∧ g i ≤ offBox486Hi i)
∨ ((∀ i, offBox487Lo i ≤ g i ∧ g i ≤ offBox487Hi i) ∨ ((∀ i, offBox488Lo i ≤ g i ∧ g i ≤ offBox488Hi i)
∨ ((∀ i, offBox489Lo i ≤ g i ∧ g i ≤ offBox489Hi i) ∨ ((∀ i, offBox490Lo i ≤ g i ∧ g i ≤ offBox490Hi i)
∨ ((∀ i, offBox491Lo i ≤ g i ∧ g i ≤ offBox491Hi i) ∨ ((∀ i, offBox492Lo i ≤ g i ∧ g i ≤ offBox492Hi i)
∨ ((∀ i, offBox493Lo i ≤ g i ∧ g i ≤ offBox493Hi i) ∨ ((∀ i, offBox494Lo i ≤ g i ∧ g i ≤ offBox494Hi i)
∨ ((∀ i, offBox495Lo i ≤ g i ∧ g i ≤ offBox495Hi i) ∨ ((∀ i, offBox496Lo i ≤ g i ∧ g i ≤ offBox496Hi i)
∨ ((∀ i, offBox497Lo i ≤ g i ∧ g i ≤ offBox497Hi i) ∨ ((∀ i, offBox498Lo i ≤ g i ∧ g i ≤ offBox498Hi i)
∨ ((∀ i, offBox499Lo i ≤ g i ∧ g i ≤ offBox499Hi i) ∨ ((∀ i, offBox500Lo i ≤ g i ∧ g i ≤ offBox500Hi i)
∨ ((∀ i, offBox501Lo i ≤ g i ∧ g i ≤ offBox501Hi i) ∨ ((∀ i, offBox502Lo i ≤ g i ∧ g i ≤ offBox502Hi i)
∨ ((∀ i, offBox503Lo i ≤ g i ∧ g i ≤ offBox503Hi i) ∨ ((∀ i, offBox504Lo i ≤ g i ∧ g i ≤ offBox504Hi i)
∨ ((∀ i, offBox505Lo i ≤ g i ∧ g i ≤ offBox505Hi i) ∨ ((∀ i, offBox506Lo i ≤ g i ∧ g i ≤ offBox506Hi i)
∨ ((∀ i, offBox507Lo i ≤ g i ∧ g i ≤ offBox507Hi i) ∨ ((∀ i, offBox508Lo i ≤ g i ∧ g i ≤ offBox508Hi i)
∨ (∀ i, offBox509Lo i ≤ g i ∧ g i ≤ offBox509Hi
i))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- **The `[25,29)` bulk table's row covering** (the membership form
`bandBulk_of_mem` consumes). -/
def BulkRowCover (g : Fin 7 → ℝ) : Prop :=
  ∃ row : BulkRow, rowOKB row = true ∧ (∀ i, rowLo row i ≤ g i ∧ g i ≤ rowHi row i)

/-- **The five `[37,39)` leaf boxes** (the hypothesis of `leaves3739_discharged`). -/
def LeafBoxes3739 (g : Fin 7 → ℝ) : Prop :=
  (∀ i, leaves3739_B1_lo i ≤ g i ∧ g i ≤ leaves3739_B1_hi i) ∨
    (∀ i, swc3739_B2_lo i ≤ g i ∧ g i ≤ swc3739_B2_hi i) ∨
      (∀ i, swc3739_B3_lo i ≤ g i ∧ g i ≤ swc3739_B3_hi i) ∨
        (∀ i, swc3739_B4_lo i ≤ g i ∧ g i ≤ swc3739_B4_hi i) ∨
          (∀ i, swc3739_B5_lo i ≤ g i ∧ g i ≤ swc3739_B5_hi i)

end Fresh.BandNoCarve.BandCompBoxes
