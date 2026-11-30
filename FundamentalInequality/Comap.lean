/-
Copyright (c) 2026 Demetrios Chiuratto Agourakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Demetrios Chiuratto Agourakis
-/
module

public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic

/-!
# Restriction of a valuative relation

Given a field embedding `f : E →+* L`, use `letI := ValuativeRel.comap f` to compare
elements of `E` by their images in `L`. For the structure map of an algebra, this
restriction makes `L` a valuative extension of `E`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §4.1.5,
  “Embeddings and extensions”, pp. 104–105.
-/

@[expose] public section

/-- Pull back the valuative relation on a field along a ring homomorphism. -/
@[instance_reducible]
noncomputable def ValuativeRel.comap {E L : Type*} [Field E] [Field L] [ValuativeRel L]
    (f : E →+* L) : ValuativeRel E :=
  .ofValuation ((valuation L).comap f)

/-- With the pulled-back relation on the base, the algebra map preserves and reflects
valuative comparisons. -/
theorem ValuativeExtension.of_comap (E L : Type*) [Field E] [Field L] [Algebra E L]
    [ValuativeRel L] :
    letI := ValuativeRel.comap (algebraMap E L)
    ValuativeExtension E L := by
  let := ValuativeRel.comap (algebraMap E L)
  exact ⟨fun _ _ ↦ (ValuativeRel.valuation L).vle_iff_le⟩
