# Rules review — bounded declaration export

Rules: 13, 18, 20. Read current rules, batch2_declaration_export_manifest_v2.json and batch2_declaration_closure_analysis_v1.json.

- Approved bounded result: twelve selected roots, 492 exported local declarations, no missing Fresh rows in those closures, no unexpected selected axioms and successful export exit. This is not a registry of every imported declaration.
- Edge direction explicitly means selected declaration to constants referenced in type/value, plus Lean inductive/recursor links. External declarations remain recorded boundary constants rather than independently rebuilt/exported proofs.
- Selected compiled G124S2.inst_arr reaches landing_cert_alive without landing_cert; selected ordinary examples reach landing_cert without landing_cert_alive. Approved user update with “selected ordinary examples” to preserve scope.
- Broad export's 180-second incomplete attempt remains preserved. Neither its timeout nor the narrower export's success changes the six independent certificate replay successes.

Final batch synthesis remains pending review.
