import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Finite-band non-identifiability. No zeta or transcendence hypotheses. -/

open Matrix
namespace ThermalLight

/-- Given a right inverse for the observation matrix, a positive mixture
admits an additional arbitrarily hot component without changing any of the
observations. The contribution η R^j exceeds B for EVERY j ≥ 3 simultaneously.

The allowed response columns v include the rows 1 (energy), R² (second
moment) and any finite list of band fractions in [0,1]. We use η=(B+1)/R³
instead of the logarithmic sequence in the paper to simplify the estimate. -/
theorem hidden_hot_source {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (V : Matrix κ ι ℝ) (W : Matrix ι κ ℝ) (inv : V * W = 1)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (v : ℝ → κ → ℝ) (hv : ∀ r ≥ 1, ∀ k, |v r k| ≤ r^2)
    (B : ℝ) (hB : 0 ≤ B) (threshold : ℝ) :
    ∃ (R η : ℝ) (w' : ι → ℝ), threshold < R ∧ 1 ≤ R ∧ 0 < η ∧
      (∀ i, 0 < w' i) ∧ V *ᵥ w' + η • v R = V *ᵥ w ∧
      ∀ j : ℕ, 3 ≤ j → B < η * R^j := by
  classical
  let C := fun i ↦ ∑ k, |W i k|
  have hC (i) : 0 ≤ C i := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
  let cutoff := fun i ↦ C i * (B+1) / w i
  let R := max (max 1 threshold) (∑ i, cutoff i) + 1
  have large : max (max 1 threshold) (∑ i, cutoff i) < R := by unfold R; linarith
  have hR : 1 ≤ R := (le_max_of_le_left (le_max_left _ _)).trans large.le
  have posR : 0 < R := zero_lt_one.trans_le hR
  let η := (B+1)/R^3
  have hη : 0 < η := by unfold η; positivity
  let diff := W *ᵥ (η • v R)
  refine ⟨R,η,w-diff,lt_of_le_of_lt (le_max_of_le_left (le_max_right _ _)) large,
    hR,hη,?_,?_,?_⟩
  · intro i
    have ci : cutoff i < R := by
      apply lt_of_le_of_lt _ large
      apply le_max_of_le_right
      exact Finset.single_le_sum (f := cutoff)
        (fun j _ ↦ div_nonneg (mul_nonneg (hC j) (by linarith)) (hw j).le)
        (Finset.mem_univ i)
    have row : |diff i| ≤ C i * (η*R^2) := by
      unfold diff C
      rw [Matrix.mulVec_apply_eq_sum, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro k _
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hη]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv R hR k) hη.le)
        (abs_nonneg _)
    have he : η*R^2 = (B+1)/R := by unfold η; field_simp
    rw [Pi.sub_apply, sub_pos]
    apply lt_of_le_of_lt ((le_abs_self _).trans row)
    rw [he, ← mul_div_assoc, div_lt_iff₀ posR]
    have h := (div_lt_iff₀ (hw i)).mp ci
    rwa [mul_comm R] at h
  · unfold diff
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, inv, Matrix.one_mulVec, sub_add_cancel]
  · intro j hj
    have eq : η * R^3 = B+1 := div_mul_cancel₀ _ (pow_ne_zero _ posR.ne')
    exact lt_of_lt_of_le (by linarith : B < η*R^3)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hj) hη.le)

end ThermalLight

