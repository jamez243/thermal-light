import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Finite thermal mixtures

The independent input family includes π. By including π once on *both*
sides of the rank estimate, the proof avoids any change of variables
theorem for algebraic independence.
-/

noncomputable section
open Set AlgebraicIndependent

namespace ThermalLight

/-- An independent family recoverable algebraically from a finite list of
parameters cannot be larger than that list. Parameters may repeat. -/
theorem parameter_count {ι κ : Type} [Fintype ι] [Fintype κ]
    {x : ι → ℂ} (p : κ → ℂ) (hx : AlgebraicIndependent ℚ x)
    (recover : ∀ i, IsAlgebraic (Algebra.adjoin ℚ (range p)) (x i)) :
    Fintype.card ι ≤ Fintype.card κ := by
  let M := matroid ℚ ℂ
  have hind : M.Indep (range x) := matroid_indep_iff.mpr hx.to_subtype_range
  have hsub : range x ⊆ M.closure (range p) := by
    rw [show M = matroid ℚ ℂ from rfl, matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    exact recover i
  have h := hind.encard_le_eRk_of_subset hsub
  rw [M.eRk_closure_eq, hx.injective.encard_range] at h
  have bound : ENat.card ι ≤ ENat.card κ := by
    refine (h.trans (M.eRk_le_encard _)).trans ?_
    simpa only [image_univ, encard_univ] using encard_image_le p univ
  simpa [ENat.card_eq_coe_fintype_card] using bound

/-- Every member of the generating family belongs to its algebraic closure. -/
theorem parameter_alg {ι : Type} (p : ι → ℂ) (i : ι) :
    IsAlgebraic (Algebra.adjoin ℚ (range p)) (p i) :=
  isAlgebraic_algebraMap
    (⟨p i, Algebra.subset_adjoin (mem_range_self i)⟩ : Algebra.adjoin ℚ (range p))

section
variable {R : Type} [CommRing R] [IsDomain R] [Algebra R ℂ]

lemma alg_div {a b : ℂ} (ha : IsAlgebraic R a) (hb : IsAlgebraic R b) :
    IsAlgebraic R (a / b) := by
  rw [div_eq_mul_inv]
  exact ha.mul (IsAlgebraic.inv_iff.mpr hb)

lemma alg_sum {ι : Type} [Fintype ι] {f : ι → ℂ}
    (h : ∀ i, IsAlgebraic R (f i)) : IsAlgebraic R (∑ i, f i) := by
  exact Finset.sum_induction f (IsAlgebraic R) (fun _ _ ↦ IsAlgebraic.add)
    isAlgebraic_zero (fun i _ ↦ h i)
end

/-- Positive bolometric energy fractions and positive RMS-scaled temperatures.
There are n + 1 components. Equal temperatures are permitted. -/
structure Blend (n : ℕ) where
  w : Fin (n+1) → ℝ
  t : Fin (n+1) → ℝ
  wpos : ∀ i, 0 < w i
  tpos : ∀ i, 0 < t i
  mass : ∑ i, w i = 1
  rms : ∑ i, w i * t i ^ 2 = 1

namespace Blend
variable {n : ℕ} (b : Blend n)

def factor (j : ℕ) : ℝ := ∑ i, b.w i * b.t i ^ j

theorem factor_pos (j : ℕ) : 0 < b.factor j :=
  Finset.sum_pos (fun i _ ↦ mul_pos (b.wpos i) (pow_pos (b.tpos i) j)) Finset.univ_nonempty

/-- One slot for π and two per component other than component zero. -/
def params : Option (Fin n ⊕ Fin n) → ℂ
  | none => Real.pi
  | some (.inl i) => b.w i.succ
  | some (.inr i) => b.t i.succ

abbrev coeffRing := Algebra.adjoin ℚ (range b.params)

theorem weight_alg (i : Fin (n+1)) : IsAlgebraic b.coeffRing (b.w i : ℂ) := by
  have rest : ∀ i : Fin n, IsAlgebraic b.coeffRing (b.w i.succ : ℂ) :=
    fun k ↦ parameter_alg b.params (some (.inl k))
  refine Fin.cases ?_ rest i
  have hm := b.mass
  rw [Fin.sum_univ_succ] at hm
  rw [eq_sub_of_add_eq hm, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sum]
  exact isAlgebraic_one.sub (alg_sum rest)

theorem temperature_alg (i : Fin (n+1)) : IsAlgebraic b.coeffRing (b.t i : ℂ) := by
  have rest : ∀ i : Fin n, IsAlgebraic b.coeffRing (b.t i.succ : ℂ) :=
    fun k ↦ parameter_alg b.params (some (.inr k))
  refine Fin.cases ?_ rest i
  have hm := b.rms
  rw [Fin.sum_univ_succ] at hm
  have ht : b.t 0 ^ 2 = (1 - ∑ i : Fin n, b.w i.succ * b.t i.succ ^ 2) / b.w 0 :=
    (eq_div_iff (b.wpos 0).ne').mpr (by rw [mul_comm]; exact eq_sub_of_add_eq hm)
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [← Complex.ofReal_pow, ht, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_sum]
  apply alg_div _ (b.weight_alg 0)
  apply isAlgebraic_one.sub
  apply alg_sum
  intro k
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  exact (b.weight_alg k.succ).mul ((rest k).pow 2)

theorem factor_alg (j : ℕ) : IsAlgebraic b.coeffRing (b.factor j : ℂ) := by
  rw [factor, Complex.ofReal_sum]
  apply alg_sum
  intro i
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  exact (b.weight_alg i).mul ((b.temperature_alg i).pow j)

/-- Non-zeta, non-π factor in the normalized Planck formula. -/
def scale (j : ℕ) : ℝ :=
  15 * ((j + 3).factorial : ℝ) * Real.sqrt (21 / 40) ^ j

theorem scale_pos (j : ℕ) : 0 < scale j := by
  unfold scale
  have h := Nat.factorial_pos (j + 3)
  positivity

theorem scale_alg (j : ℕ) : IsAlgebraic ℚ (scale j : ℂ) := by
  have hs : IsAlgebraic ℚ (Real.sqrt (21 / 40) : ℂ) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    convert isAlgebraic_ratCast ℚ (A := ℂ) (21/40) using 1
    norm_num
  unfold scale
  push_cast
  have h15 : IsAlgebraic ℚ (15 : ℂ) := by
    simpa using isAlgebraic_natCast (R := ℚ) (A := ℂ) 15
  exact (h15.mul (isAlgebraic_natCast _)).mul (hs.pow j)

/-- Energy-weighted raw frequency moment divided by the RMS frequency to
the same power, given by the closed form in the note. We use complex values
to match the Riemann zeta function in Mathlib. -/
def moment (j : ℕ) : ℂ :=
  ((scale j : ℂ) * b.factor j) * riemannZeta ((j : ℂ) + 4) /
    (Real.pi : ℂ) ^ (j + 4)

/-- Algebraicity of an observed moment recovers algebraicity of the
corresponding zeta value over the parameter ring. -/
theorem recover_zeta (j : ℕ) (h : IsAlgebraic ℚ (b.moment j)) :
    IsAlgebraic b.coeffRing (riemannZeta ((j : ℂ) + 4)) := by
  have hp : IsAlgebraic b.coeffRing (Real.pi : ℂ) := parameter_alg b.params none
  have hc : IsAlgebraic b.coeffRing (scale j : ℂ) :=
    (scale_alg j).extendScalars (algebraMap ℚ b.coeffRing).injective
  have hm : IsAlgebraic b.coeffRing (b.moment j) :=
    h.extendScalars (algebraMap ℚ b.coeffRing).injective
  have hα : (scale j : ℂ) * b.factor j ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (scale_pos j).ne')
      (Complex.ofReal_ne_zero.mpr (b.factor_pos j).ne')
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have goal := alg_div (hm.mul (hp.pow (j+4))) (hc.mul (b.factor_alg j))
  rw [moment, div_mul_cancel₀ _ (pow_ne_zero _ hπ), mul_div_cancel_left₀ _ hα] at goal
  exact goal

/-- A finite list of independent inputs, π plus the selected zeta values.
Here k encodes odd order 2*k+1. -/
def selected (s : Finset ℕ) : Option (↥s) → ℂ
  | none => Real.pi
  | some k => riemannZeta (((2 * k.val + 1 : ℕ) : ℂ) + 4)

/-- A direct upper bound for any chosen finite set of odd orders.
Only independence of π and the selected zeta values is needed. -/
theorem count_of_selected (s : Finset ℕ)
    (hind : AlgebraicIndependent ℚ (selected s))
    (h : ∀ k ∈ s, IsAlgebraic ℚ (b.moment (2*k+1))) :
    s.card ≤ 2 * (n + 1) - 2 := by
  have bound := parameter_count b.params hind (by
    intro i
    cases i with
    | none => exact parameter_alg b.params none
    | some k => exact b.recover_zeta _ (h k.val k.property))
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at bound
  omega

end Blend

/-- The precise hypothesis in the published Hoffman theorem, kept as a
proposition so that this Mathlib project never assumes an axiom. -/
def OddZetaIndependence : Prop :=
  AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun
    | (none : Option ℕ) => (Real.pi : ℂ)
    | some n => riemannZeta (2 * n + 3))

theorem selected_independent (H : OddZetaIndependence) (s : Finset ℕ) :
    AlgebraicIndependent ℚ (Blend.selected s) := by
  unfold OddZetaIndependence at H
  let shift : ↥s → ℕ := fun k => k.val + 1
  have inj : Function.Injective shift := by
    intro i j he
    exact Subtype.ext (Nat.add_right_cancel he)
  have all := H.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
  convert all.comp (Option.map shift) (Option.map_injective inj) using 1
  funext i
  cases i with
  | none => rfl
  | some k =>
    simp only [Blend.selected, Function.comp_apply, Option.map_some, shift]
    congr 1
    push_cast
    ring

/-- Main theorem. Each k in s stands for positive odd order 2*k+1.
With K = n+1 components at most 2K-2 such observations can be algebraic. -/
theorem finite_odd_bound (H : OddZetaIndependence) {n : ℕ} (b : Blend n)
    (s : Finset ℕ) (h : ∀ k ∈ s, IsAlgebraic ℚ (b.moment (2*k+1))) :
    s.card ≤ 2 * (n+1) - 2 :=
  b.count_of_selected s (selected_independent H s) h

/-- If the first and third moments of a two-component mixture are
algebraic, the fifth is transcendental. -/
theorem two_source_fifth (H : OddZetaIndependence) (b : Blend 1)
    (h1 : IsAlgebraic ℚ (b.moment 1)) (h3 : IsAlgebraic ℚ (b.moment 3)) :
    Transcendental ℚ (b.moment 5) := by
  intro h5
  have hx := finite_odd_bound H b {0,1,2} (by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact h1
    · exact h3
    · exact h5)
  exact (by decide : ¬ (({0,1,2} : Finset ℕ).card ≤ 2*(1+1)-2)) hx

end ThermalLight

#print axioms ThermalLight.finite_odd_bound
#print axioms ThermalLight.two_source_fifth

