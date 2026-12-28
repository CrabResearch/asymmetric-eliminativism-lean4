# asymmetric-eliminativism-lean4

Lean 4 (`v4.34.1`) pure-Mathlib formalization for *Is an LLM Conscious? Asymmetric Eliminativism and the Choice of a Test* (Concept DOI `10.5281/zenodo.20041561`).

- **Toolchain**: `leanprover/lean4:v4.34.1`
- **Dependencies**: `mathlib` (`d13f23b723b8a846827a245b89c10fc7d3f11612`) only.
- **Verify root**: `AsymmetricEliminativism.VerifyRoot`
- **Audited endpoints**: `AsymmetricEliminativism/AxiomAudit.lean` (15 endpoints including `anonymous_iff_count`, `mixed_count`, `odd_count`, `tied_count`, `may_odd`, `anonymous_neutral_even`, `same_actions`, `same_expected_losses`, `common_optimal_risk`, `hidden_evidence_strict`, `upper_bound_rule`, and `cs_main`).
- **Permitted axioms**: strictly `[propext, Classical.choice, Quot.sound]`.
