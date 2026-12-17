import ThermalLight.Attain
import ThermalLight.Response
import ThermalLight.Interpolation

/-! The infinite-support result for the actual finite energy bands.
Temperatures are measured in units of their bolometric RMS.
A measure with density w is represented by integrating against w dμ.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace ThermalLight

theorem coeff_complex (j : ℕ) :
    (thermalCoeff j : ℂ) = (Blend.scale j : ℂ) * riemannZeta (↑(j+4 : ℕ)) /
      (Real.pi : ℂ)^(j+4) := by
  rw [zeta_nat_eq_tsum_of_gt_one (by omega : 1 < j+4)]
  simp [thermalCoeff,Complex.ofReal_tsum]

@[simp] theorem coeff_zero : thermalCoeff 0 = 1 := by
  apply Complex.ofReal_injective
  rw [coeff_complex, show ((0+4:ℕ):ℂ) = 4 by norm_num, riemannZeta_four]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  norm_num [Blend.scale,Nat.factorial]
  field_simp

@[simp] theorem coeff_two : thermalCoeff 2 = 1 := by
  have h3 := bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide)
  have h5 := bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide)
  have s5 := sum_bernoulli 5
  have s7 := sum_bernoulli 7
  norm_num [Finset.sum_range_succ, Nat.choose, h3, h5, bernoulli_one, bernoulli_two] at s5 s7
  have hb : bernoulli 6 = 1/42 := by linarith
  have hz := riemannZeta_two_mul_nat (k := 3) (by decide)
  norm_num [hb, Nat.factorial] at hz
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  apply Complex.ofReal_injective
  rw [coeff_complex, show ((2+4:ℕ):ℂ) = 6 by norm_num, hz, Blend.scale,
    Real.sq_sqrt (by norm_num)]
  norm_num [Nat.factorial]
  field_simp
  norm_num

/-- Enumerates exactly the positive orders other than 2, starting 1,3,4,5,… -/
def order (n : ℕ) := if n = 0 then 1 else n+2

theorem order_range (j : ℕ) : (∃ n, order n = j) ↔ j ≠ 0 ∧ j ≠ 2 := by
  constructor
  · rintro ⟨n,rfl⟩; unfold order; split <;> omega
  · rintro ⟨h,h'⟩
    refine ⟨j-2,?_⟩
    unfold order
    split <;> omega

def energyMoment (μ : Measure Temp) (w : Weight) (j : ℕ) : ℝ :=
  thermalCoeff j * ∫ t, power j t * w t ∂μ

def bandEnergy (μ : Measure Temp) (w : Weight) (B : Band) : ℝ :=
  (15/Real.pi^4) * ∫ t, reading B t * w t ∂μ

/-- Baseline total energy, second frequency moment, and each integrated
detector reading stay fixed. The pointwise relative change is small. -/
def Preserves {ι : Type} (μ : Measure Temp) (B : ι → Band) (ε : ℝ) (w : Weight) : Prop :=
  (∀ t, 0 < w t ∧ |w t - 1| < ε) ∧
  energyMoment μ w 0 = 1 ∧ energyMoment μ w 2 = 1 ∧
  ∀ i, bandEnergy μ w (B i) = bandEnergy μ 1 (B i)

section
variable {ι : Type} [Fintype ι] {μ : Measure Temp} [IsProbabilityMeasure μ]

/-- A single common construction can use either dense rule. -/
lemma reweight_dense (hs : μ.support.Infinite)
    (hm : ∀ k, Integrable (power k) μ) (hr : (∫ t, power 2 t ∂μ) = 1)
    (B : ι → Band) {ε : ℝ} (he : 0 < ε)
    (D : Set ℝ → Set ℝ) (hd : ∀ s : Set ℝ, s.Finite → Dense (D s)) :
    ∃ w : Weight, Preserves μ B ε w ∧ ∀ n, energyMoment μ w (order n) ∈
      D ((fun i ↦ energyMoment μ w (order i)) '' Iio n) := by
  let base := fun b : Bool ↦ if b then (2 : ℕ) else 0
  let F : (Bool ⊕ ι) → Weight →L[ℝ] ℝ := Sum.elim
    (fun b ↦ test μ (power (base b)) (hm _))
    (fun i ↦ test μ (reading (B i)) (reading_int μ _))
  let L := fun n ↦ thermalCoeff (order n) • test μ (power (order n)) (hm _)
  have dirs (n : ℕ) : ∃ v, (∀ i, F i v = 0) ∧ (∀ i < n, L i v = 0) ∧ L n v ≠ 0 := by
    let k : Bool ⊕ Fin n → ℕ := Sum.elim base (fun i ↦ order i.val)
    have hk : ∀ i, k i ≤ order n + 2 ∧ k i ≠ order n := by
      rintro (b | i)
      · cases b <;> simp [k,base,order] <;> split <;> omega
      · have hi := i.isLt
        simp only [k,Sum.elim_inr,order]
        split_ifs <;> omega
    obtain ⟨v,hk',hb,hn⟩ := new_direction hs hm B k (order n)
      (by unfold order; split <;> omega) hk
    refine ⟨v, ?_, ?_, ?_⟩
    · rintro (b|i)
      · exact hk' (.inl b)
      · exact hb i
    · intro i hi
      change thermalCoeff (order i) * test μ (power (order i)) (hm _) v = 0
      exact mul_eq_zero_of_right _ (hk' (.inr ⟨i,hi⟩))
    · exact mul_ne_zero (thermalCoeff_pos _).ne' hn
  obtain ⟨w, hw, same, hits⟩ := dense_interpolation F L dirs D hd (1:Weight) (lt_min he one_pos)
  have pt (t : Temp) : |w t - 1| < min ε 1 := by
    rw [dist_comm,dist_eq_norm] at hw
    exact lt_of_le_of_lt ((w-1).norm_coe_le_norm t) hw
  have fixed (b : Bool) : (∫ t, power (base b) t * w t ∂μ) = ∫ t, power (base b) t ∂μ := by
    have h := same (.inl b)
    change (∫ t, power (base b) t * w t ∂μ) = (∫ t, power (base b) t * 1 ∂μ) at h
    simpa using h
  refine ⟨w, ⟨?_,?_,?_,?_⟩,hits⟩
  · intro t
    have h := (pt t).trans_le (min_le_right _ _)
    exact ⟨by linarith [(abs_lt.mp h).1], (pt t).trans_le (min_le_left _ _)⟩
  · rw [energyMoment, coeff_zero, show 0 = base false from rfl, fixed]
    simp [base,power]
  · rw [energyMoment, coeff_two, show 2 = base true from rfl, fixed]
    simpa [base] using hr
  · intro i
    exact congrArg (fun x : ℝ ↦ 15/Real.pi^4 * x) (same (.inr i))

/-- The two spectra can be chosen at once, for every positive tolerance
and every fixed finite family of positive finite bands. -/
theorem infinite_support (hs : μ.support.Infinite)
    (hm : ∀ k, Integrable (power k) μ) (hr : (∫ t, power 2 t ∂μ) = 1)
    (B : ι → Band) {ε : ℝ} (he : 0 < ε) :
    ∃ u v : Weight, Preserves μ B ε u ∧ Preserves μ B ε v ∧
      (∀ j, ∃ q : ℚ, energyMoment μ u j = q) ∧
      AlgebraicIndependent ℚ (fun n ↦ energyMoment μ v (order n)) := by
  obtain ⟨u,hu,ru⟩ := reweight_dense hs hm hr B he (fun _ ↦ Set.range ((↑) : ℚ → ℝ))
    (fun _ _ ↦ Rat.denseRange_cast)
  obtain ⟨v,hv,rv⟩ := reweight_dense hs hm hr B he avoid avoid_dense
  refine ⟨u,v,hu,hv,?_,independent_of_avoid _ rv⟩
  intro j
  by_cases z : j = 0
  · exact ⟨1, by rw [z,hu.2.1]; norm_num⟩
  by_cases h2 : j = 2
  · exact ⟨1, by rw [h2,hu.2.2.1]; norm_num⟩
  obtain ⟨n,rfl⟩ := (order_range j).mpr ⟨z,h2⟩
  obtain ⟨q,hq⟩ := ru n
  exact ⟨q,hq.symm⟩
end

section
variable {ι : Type} {μ : Measure Temp} {B : ι → Band} {ε : ℝ} {w : Weight}

variable [IsProbabilityMeasure μ]

lemma relative_error (hw : Preserves μ B ε w) {f : Temp → ℝ}
    (hf : Integrable f μ) (hp : ∀ t, 0 < f t) :
    |(∫ t, f t * w t ∂μ) - (∫ t, f t ∂μ)| < ε * (∫ t, f t ∂μ) := by
  rw [← integral_sub (weighted_int hf w) hf, ← Real.norm_eq_abs, ← integral_const_mul]
  refine lt_of_le_of_lt (norm_integral_le_integral_norm _) ?_
  have hnorm : Integrable (fun t ↦ ‖f t * w t - f t‖) μ := ((weighted_int hf w).sub hf).norm
  rw [← sub_pos, ← integral_sub (hf.const_mul ε) hnorm]
  have pos (t : Temp) : 0 < ε * f t - ‖f t * w t - f t‖ := by
    rw [sub_pos, Real.norm_eq_abs, ← mul_sub_one, abs_mul, abs_of_pos (hp t), mul_comm]
    exact mul_lt_mul_of_pos_right (hw.1 t).2 (hp t)
  apply (integral_pos_iff_support_of_nonneg (fun t ↦ (pos t).le)
    ((hf.const_mul ε).sub hnorm)).mpr
  rw [Function.support_eq_univ (fun t ↦ (pos t).ne'), measure_univ]
  exact one_pos

/-- Unit-energy density at dimensionless frequency x. -/
def radiance (x : ℝ) (t : Temp) : ℝ :=
  (15/Real.pi^4) * (Band.kernel (x/t.val) / t.val)

def spectrum (μ : Measure Temp) (w : Weight) (x : ℝ) : ℝ :=
  ∫ t, radiance x t * w t ∂μ

theorem spectrum_close (hw : Preserves μ B ε w) {x : ℝ} (hx : 0 < x) :
    |spectrum μ w x - spectrum μ 1 x| < ε * spectrum μ 1 x := by
  have hp (t : Temp) : 0 < radiance x t := by
    have ht : 0 < t.val := t.property
    have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hx ht))
    unfold radiance Band.kernel
    positivity
  have hi : Integrable (radiance x) μ := by
    apply (integrable_const (15/Real.pi^4 * (24/x))).mono'
    · apply Measurable.aestronglyMeasurable
      unfold radiance Band.kernel
      fun_prop
    apply Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs, abs_of_pos (hp t), radiance]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have ht : 0 < t.val := t.property
    let u := x/t.val
    have up := div_pos hx ht
    change 0 < u at up
    have ep := sub_pos.mpr (Real.one_lt_exp_iff.mpr up)
    have sum := Real.sum_le_exp_of_nonneg up.le 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at sum
    have H : u^4 ≤ 24*(Real.exp u-1) := by linarith [sq_nonneg u, pow_pos up 3]
    calc
      _ ≤ 24/u/t.val := by
        apply div_le_div_of_nonneg_right _ ht.le
        change u^3 / (Real.exp u - 1) ≤ 24/u
        rw [div_le_div_iff₀ ep up, ← pow_succ]
        exact H
      _ = 24/x := by dsimp [u]; field_simp
  simpa [spectrum] using relative_error hw hi hp
end
end ThermalLight
