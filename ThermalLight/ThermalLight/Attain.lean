import ThermalLight.Finite
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.PSeries
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section
open Set Filter Polynomial
open scoped Topology

namespace ThermalLight.Attain

lemma variations_lt (p : ℝ[X]) (hp : p ≠ 0) :
    p.signVariations < p.support.card := by
  have size := card_support_eraseLead_add_one hp
  by_cases he : p.eraseLead = 0
  · have eq := p.eraseLead_add_monomial_natDegree_leadingCoeff
    rw [he, zero_add] at eq
    have hh : p.signVariations = 0 := eq ▸ signVariations_monomial _ _
    omega
  · have h := variations_lt p.eraseLead he
    have := signVariations_le_eraseLead_succ p
    omega
termination_by p.support.card
decreasing_by omega

lemma double_roots {ι : Type} [Fintype ι] {t : ι → ℝ}
    (ht : ∀ i, 0 < t i) (hi : Function.Injective t)
    (p : ℝ[X]) (hp : p.support.card ≤ 2 * Fintype.card ι)
    (h : ∀ i, p.eval (t i) = 0 ∧ p.derivative.eval (t i) = 0) : p = 0 := by
  classical
  by_contra ne
  let s := Finset.univ.image t
  have bound : s.val + s.val ≤ p.roots.filter (0 < ·) := by
    refine Multiset.le_iff_count.mpr fun a ↦ ?_
    by_cases ha : a ∈ s
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      rw [Multiset.count_add, Multiset.count_filter_of_pos (ht i), count_roots,
        Multiset.nodup_iff_count_eq_one.mp s.nodup _ ha]
      exact (one_lt_rootMultiplicity_iff_isRoot ne).mpr (h i)
    · simp [ha]
  have hcount := Multiset.card_le_card bound
  have hdesc := roots_countP_pos_le_signVariations p
  rw [Multiset.countP_eq_card_filter] at hdesc
  rw [Multiset.card_add, Finset.card_val, Finset.card_image_of_injective _ hi,
    Finset.card_univ] at hcount
  have := variations_lt p ne
  omega

variable {ι : Type} [Fintype ι] {J : Finset ℕ}
abbrev Space (ι : Type) := (ι → ℝ) × (ι → ℝ)

def raw (J : Finset ℕ) (x : Space ι) (j : ↥J) : ℝ :=
  ∑ i, x.1 i * x.2 i ^ j.val

def poly (L : (↥J → ℝ) →ₗ[ℝ] ℝ) : ℝ[X] :=
  ∑ j : ↥J, monomial j.val (L (Pi.single j 1))

lemma coeff_poly (L : (↥J → ℝ) →ₗ[ℝ] ℝ) (j : ↥J) :
    (poly L).coeff j.val = L (Pi.single j 1) := by
  unfold poly
  rw [finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [coeff_monomial, show k.val ≠ j.val from fun e ↦ hk (Subtype.ext e)]
  · simp

lemma poly_size (L : (↥J → ℝ) →ₗ[ℝ] ℝ) : (poly L).support.card ≤ J.card := by
  apply Finset.card_le_card
  intro m hm
  contrapose! hm
  rw [mem_support_iff, not_not, poly, finsetSum_coeff]
  exact Finset.sum_eq_zero (fun i _ ↦ by
    simp [coeff_monomial, show i.val ≠ m from fun e ↦ hm (e ▸ i.property)])

lemma expand (L : (↥J → ℝ) →ₗ[ℝ] ℝ) (y : ↥J → ℝ) :
    L y = ∑ j, y j * L (Pi.single j 1) := by
  have h : (∑ j, y j • (Pi.single j 1 : ↥J → ℝ)) = y := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = L (∑ j, y j • (Pi.single j 1 : ↥J → ℝ)) := congrArg L h.symm
    _ = _ := by simp

lemma expand_raw (L : (↥J → ℝ) →ₗ[ℝ] ℝ) (x : Space ι) :
    L (raw J x) = ∑ i, x.1 i * (poly L).eval (x.2 i) := by
  rw [expand]
  simp only [raw, Finset.sum_mul, poly, eval_finsetSum, eval_monomial, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

lemma raw_open (J : Finset ℕ) (hj : J.card ≤ 2 * Fintype.card ι)
    (x : Space ι) (hw : ∀ i, 0 < x.1 i) (ht : ∀ i, 0 < x.2 i) (hi : Function.Injective x.2) :
    Filter.map (raw J) (𝓝 x) = 𝓝 (raw J x) := by
  classical
  have cd : ContDiff ℝ 1 (raw J : Space ι → ↥J → ℝ) := by
    apply contDiff_pi.mpr
    intro j
    unfold raw
    fun_prop
  let A := fderiv ℝ (raw J) x
  have ha : HasStrictFDerivAt (raw J) A x := cd.hasStrictFDerivAt one_ne_zero
  apply ha.map_nhds_eq_of_surj
  by_contra h
  obtain ⟨L,ne,ker⟩ := (LinearMap.range A.toLinearMap).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
  have zero (v : Space ι) :
      (∑ i, (v.1 i * (poly L).eval (x.2 i) +
        x.1 i * ((poly L).derivative.eval (x.2 i) * v.2 i))) = 0 := by
    let line := fun a : ℝ ↦ x + a • v
    have hl : HasDerivAt line v 0 := by
      simpa [line] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
    have hu := ha.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp [line])
    have hz := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hu
    have hk : L (A v) = 0 := ker (show A v ∈ LinearMap.range A.toLinearMap from ⟨v,rfl⟩)
    change HasDerivAt (fun a ↦ L (raw J (line a))) (L (A v)) 0 at hz
    simp only [hk, expand_raw] at hz
    refine HasDerivAt.unique (HasDerivAt.fun_sum (fun i _ ↦ ?_)) hz
    have h1 : HasDerivAt (fun a ↦ (line a).1 i) (v.1 i) 0 := by
      simpa [line] using (((hasDerivAt_id' (0:ℝ)).mul_const (v.1 i)).const_add (x.1 i))
    have h2 : HasDerivAt (fun a ↦ (line a).2 i) (v.2 i) 0 := by
      simpa [line] using (((hasDerivAt_id' (0:ℝ)).mul_const (v.2 i)).const_add (x.2 i))
    simpa [Function.comp_def, line] using! h1.mul (((poly L).hasDerivAt _).comp 0 h2)
  have hpoly : poly L = 0 := by
    refine double_roots ht hi _ ((poly_size L).trans hj) fun i ↦ ?_
    constructor
    · simpa [Pi.single_apply] using zero (Pi.single i 1, 0)
    · have hh := zero (0, Pi.single i 1)
      simpa [Pi.single_apply, mul_ite, (hw i).ne'] using hh
  apply ne
  apply LinearMap.ext
  intro y
  rw [expand, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [← coeff_poly, hpoly]; simp

def good (x : Space ι) : Prop :=
  (∀ i, 0 < x.1 i) ∧ (∀ i, 0 < x.2 i) ∧ Function.Injective x.2

lemma good_mem {x : Space ι} (hx : good x) : {y | good y} ∈ 𝓝 x := by
  have w : ∀ᶠ y in 𝓝 x, ∀ i, 0 < y.1 i := eventually_all.mpr fun i ↦
    (show ContinuousAt (fun z : Space ι ↦ z.1 i) x by fun_prop).eventually (lt_mem_nhds (hx.1 i))
  have t : ∀ᶠ y in 𝓝 x, ∀ i, 0 < y.2 i := eventually_all.mpr fun i ↦
    (show ContinuousAt (fun z : Space ι ↦ z.2 i) x by fun_prop).eventually (lt_mem_nhds (hx.2.1 i))
  have d : ∀ᶠ y in 𝓝 x, ∀ i j, i ≠ j → y.2 i ≠ y.2 j := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ ne ↦ (ne e).elim
    have h := (show ContinuousAt (fun z : Space ι ↦ z.2 i - z.2 j) x by fun_prop).eventually_ne
      (sub_ne_zero.mpr (hx.2.2.ne e))
    exact h.mono fun _ h' _ ↦ sub_ne_zero.mp h'
  exact (w.and (t.and d)).mono fun _ hy ↦ ⟨hy.1, hy.2.1,
    fun {i j} eq ↦ by_contra fun ne ↦ hy.2.2 i j ne eq⟩

lemma seed (n : ℕ) : ∃ b : Blend n, Function.Injective b.t := by
  let v := fun i : Fin (n+1) ↦ (i.val : ℝ) + 1
  let w : ℝ := 1 / (↑(n+1 : ℕ) : ℝ)
  have hw : 0 < w := by unfold w; positivity
  have hv (i) : 0 < v i := by unfold v; positivity
  let s := ∑ i, w * v i ^ 2
  have hs : 0 < s := Finset.sum_pos (fun i _ ↦ mul_pos hw (pow_pos (hv i) _)) Finset.univ_nonempty
  let m : Blend n := {
    w := fun _ ↦ w
    t := fun i ↦ v i / Real.sqrt s
    wpos := fun _ ↦ hw
    tpos := fun i ↦ div_pos (hv i) (Real.sqrt_pos.2 hs)
    mass := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w]
      field_simp
    rms := by
      simp only [div_pow, Real.sq_sqrt hs.le, ← mul_div_assoc, ← Finset.sum_div]
      exact div_self hs.ne'
  }
  refine ⟨m, fun i j he ↦ ?_⟩
  have hvv : v i = v j := (div_left_inj' (Real.sqrt_pos.2 hs).ne').mp he
  exact Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel hvv))

end ThermalLight.Attain

namespace ThermalLight

/-- Universal factor multiplying the raw temperature moment. -/
def thermalCoeff (j : ℕ) : ℝ :=
  Blend.scale j * (∑' i : ℕ, 1/(i : ℝ)^(j+4)) / Real.pi^(j+4)

theorem thermalCoeff_pos (j : ℕ) : 0 < thermalCoeff j := by
  have su := Real.summable_one_div_nat_pow.mpr (by omega : 1 < j+4)
  have hz := su.tsum_pos (fun i ↦ by positivity) 1 (by norm_num)
  exact div_pos (mul_pos (Blend.scale_pos j) hz) (pow_pos Real.pi_pos _)

theorem moment_real {n : ℕ} (b : Blend n) (j : ℕ) :
    b.moment j = ((thermalCoeff j * b.factor j : ℝ) : ℂ) := by
  rw [Blend.moment, show (j:ℂ)+4 = ((j+4:ℕ):ℂ) by push_cast; rfl,
    zeta_nat_eq_tsum_of_gt_one (by omega : 1 < j+4)]
  unfold thermalCoeff
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_tsum,
    Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_natCast]
  ring

open Attain

/-- For any prescribed set of 2K−2 positive odd orders (encoded by k ↦ 2k+1)
some blend of K distinct positive temperatures makes all of them rational. -/
theorem attainability (n : ℕ) (s : Finset ℕ) (hs : s.card = 2*n) :
    ∃ b : Blend n, Function.Injective b.t ∧
      ∀ k ∈ s, ∃ q : ℚ, b.moment (2*k+1) = (q : ℂ) := by
  let J := insert 0 (insert 2 (s.image (fun k ↦ 2*k+1)))
  have sz : J.card ≤ 2 * Fintype.card (Fin (n+1)) := by
    rw [Fintype.card_fin]
    unfold J
    exact (Finset.card_insert_le _ _).trans <| by
      have h := Finset.card_insert_le 2 (s.image (fun k ↦ 2*k+1))
      have h' : (s.image (fun k ↦ 2*k+1)).card ≤ s.card := Finset.card_image_le
      omega
  obtain ⟨b,hb⟩ := seed n
  let x : Space (Fin (n+1)) := (b.w,b.t)
  have nh : raw J '' {y : Space (Fin (n+1)) | good y} ∈ 𝓝 (raw J x) := by
    rw [← raw_open J sz x b.wpos b.tpos hb]
    exact image_mem_map (good_mem ⟨b.wpos,b.tpos,hb⟩)
  obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhds_iff.mp nh
  have approx (j : ↥J) : ∃ y : ℝ, dist y (raw J x j) < δ ∧
      ((j.val = 0 ∨ j.val = 2) → y = raw J x j) ∧
      ((j.val ≠ 0 ∧ j.val ≠ 2) → ∃ q : ℚ, thermalCoeff j.val * y = q) := by
    by_cases h : j.val = 0 ∨ j.val = 2
    · exact ⟨_, by simpa using hδ, fun _ ↦ rfl, fun h' ↦ (not_or.mpr h' h).elim⟩
    let c := thermalCoeff j.val
    have hc : 0 < c := thermalCoeff_pos _
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (raw J x j - δ)*c < (raw J x j + δ)*c from
      mul_lt_mul_of_pos_right (by linarith) hc)
    refine ⟨q/c, ?_, fun he ↦ (h he).elim, fun _ ↦ ⟨q,mul_div_cancel₀ _ hc.ne'⟩⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [(lt_div_iff₀ hc).mpr hq, (div_lt_iff₀ hc).mpr hq']
  choose y hy using approx
  obtain ⟨z, hz, eq⟩ := ball (show y ∈ Metric.ball (raw J x) δ from
    (dist_pi_lt_iff hδ).mpr fun i ↦ (hy i).1)
  have fixed (j : ↥J) (hj : j.val = 0 ∨ j.val = 2) :
      raw J z j = raw J x j := (congrFun eq j).trans ((hy j).2.1 hj)
  let m : Blend n := {
    w := z.1
    t := z.2
    wpos := hz.1
    tpos := hz.2.1
    mass := by
      simpa [raw,x,b.mass] using fixed ⟨0, by simp [J]⟩ (.inl rfl)
    rms := by simpa [raw,x,b.rms] using fixed ⟨2, by simp [J]⟩ (.inr rfl)
  }
  refine ⟨m, hz.2.2, fun k hk ↦ ?_⟩
  let j : ↥J := ⟨2*k+1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ hk))⟩
  obtain ⟨q,hq⟩ := (hy j).2.2 (by dsimp [j]; omega)
  refine ⟨q, ?_⟩
  rw [moment_real, show m.factor (2*k+1) = y j from congrFun eq j, hq]
  simp

end ThermalLight

