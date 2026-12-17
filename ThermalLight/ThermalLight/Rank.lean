import ThermalLight.Finite

noncomputable section
open Set AlgebraicIndependent

namespace ThermalLight

/-- The selected odd-order measurements as a set of values. -/
def observed {n : ℕ} (b : Blend n) (s : Finset ℕ) : Set ℂ :=
  (fun k : ℕ ↦ b.moment (2*k+1)) '' (s : Set ℕ)

/-- Quantitative refinement. Among m selected odd orders at least m − 2n
observed values are algebraically independent, for n + 1 components. -/
theorem independent_subset (H : OddZetaIndependence) {n : ℕ}
    (b : Blend n) (s : Finset ℕ) :
    ∃ I ⊆ observed b s, AlgebraicIndepOn ℚ id I ∧ s.card ≤ (2:ℕ)*n + I.encard := by
  let M := matroid ℚ ℂ
  let X := range b.params
  let Y := observed b s
  let R := Algebra.adjoin ℚ (X ∪ Y)
  have incl : b.coeffRing ≤ R := Algebra.adjoin_mono subset_union_left
  have hi := selected_independent H s
  have hi' : M.Indep (range (Blend.selected s)) :=
    matroid_indep_iff.mpr hi.to_subtype_range
  have hs : range (Blend.selected s) ⊆ M.closure (X ∪ Y) := by
    rw [show M = matroid ℚ ℂ from rfl, matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    change IsAlgebraic R (Blend.selected s i)
    cases i with
    | none =>
      exact (parameter_alg b.params none).tower_top_of_subalgebra_le incl
    | some k =>
      let j := 2*k.val + 1
      have hm : IsAlgebraic R (b.moment j) :=
        isAlgebraic_algebraMap (⟨b.moment j, Algebra.subset_adjoin
          (Or.inr (show b.moment j ∈ Y from ⟨k.val, k.property, rfl⟩))⟩ : R)
      have hp : IsAlgebraic R (Real.pi : ℂ) :=
        (parameter_alg b.params none).tower_top_of_subalgebra_le incl
      have hc := (Blend.scale_alg j).extendScalars (algebraMap ℚ R).injective
      have hf := (b.factor_alg j).tower_top_of_subalgebra_le incl
      have hα : (Blend.scale j : ℂ) * b.factor j ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (Blend.scale_pos j).ne')
          (Complex.ofReal_ne_zero.mpr (b.factor_pos j).ne')
      have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hz := alg_div (hm.mul (hp.pow (j+4))) (hc.mul hf)
      rw [Blend.moment, div_mul_cancel₀ _ (pow_ne_zero _ hπ), mul_div_cancel_left₀ _ hα] at hz
      exact hz
  obtain ⟨I,hI⟩ := M.exists_isBasis Y
  refine ⟨I, hI.subset, matroid_indep_iff.mp hI.indep, ?_⟩
  have h := hi'.encard_le_eRk_of_subset hs
  rw [M.eRk_closure_eq, hi.injective.encard_range] at h
  have hX : X.encard ≤ ENat.card (Option (Fin n ⊕ Fin n)) := by
    simpa only [image_univ, encard_univ] using encard_image_le b.params univ
  have hle := (h.trans (M.eRk_union_le_encard_add_eRk X Y)).trans
    (add_le_add_left hX (M.eRk Y))
  rw [← hI.encard_eq_eRk] at hle
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_option, Fintype.card_coe,
    Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hle
  rw [add_right_comm _ 1 I.encard] at hle
  have hh := (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hle
  simpa [two_mul] using hh

end ThermalLight

