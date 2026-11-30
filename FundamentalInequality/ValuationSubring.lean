/-
Copyright (c) 2026 Demetrios Chiuratto Agourakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Demetrios Chiuratto Agourakis
-/
module

public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# A valuation subring criterion for valuative extensions

For a field extension `L/K`, the condition that the valuation ring of `L` intersects
`K` in its given valuation ring is expressed by pulling back along `algebraMap K L`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §4.1.5,
  “Embeddings and extensions”, p. 105.
-/

public section

open ValuativeRel

/-- A valuative relation on an extension field extends the one on the base exactly when
its valuation subring pulls back to the valuation subring of the base. -/
theorem ValuativeExtension.iff_comap_valuationSubring_eq (K L : Type*) [Field K] [Field L]
    [Algebra K L] [ValuativeRel K] [ValuativeRel L] :
    ValuativeExtension K L ↔
      (valuation L).valuationSubring.comap (algebraMap K L) = (valuation K).valuationSubring := by
  change ValuativeExtension K L ↔
    ((valuation L).comap (algebraMap K L)).valuationSubring = (valuation K).valuationSubring
  rw [← Valuation.isEquiv_iff_valuationSubring]
  constructor
  · intro h
    exact ValuativeRel.isEquiv _ _
  · intro h
    exact ⟨fun x y ↦ (valuation L).vle_iff_le.trans
      ((h x y).trans (valuation K).vle_iff_le.symm)⟩
