import Fresh.BandAssemblyReduced

/-!
# Footprint check of the terminal reduction (handoff, 2026-11-23)

New file; nothing existing is edited.  Records, by `#check` and `#print axioms`, what
`Fresh.BandAssemblyReduced.lonelyRunnerEight_of_band_tail` consumes: the two premises
`BandCertData` and `TailBelow17` and nothing else.  The M4 per-box premise
`M4BoxNoCarvePinned` and the chain premise `ChainBoxSoundPinned` are supplied inside it
(zone certificates, log E925), so the M4 whole-forest mass run and the select rung of box
(1,3,4,5,5,5,7) feed a premise the terminal reduction no longer takes.

The tail strip check (`Fresh.TailStrip49Checked`, which uses `native_decide`) is audited
separately in `Fresh/HandoffFootprintTail_v1.lean`, so this audit needs no staging of it.
-/

#check @Fresh.BandAssemblyReduced.lonelyRunnerEight_of_band_tail
#print axioms Fresh.BandAssemblyReduced.lonelyRunnerEight_of_band_tail
#print axioms Fresh.M4ZoneChunks.m4BoxNoCarvePinned_proved
#print axioms Fresh.ChainZone.chainBoxSoundPinned_proved
