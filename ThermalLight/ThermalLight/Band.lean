import Mathlib

/-! Weighted thermal band integrals. We use y = 1/t so the two endpoints
are a*y and b*y. The common factor 15/π⁴ is immaterial for equality. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace ThermalLight

structure Band where
  a : ℝ
  b : ℝ
  pos : 0 < a
  lt : a < b

namespace Band

def kernel (u : ℝ) : ℝ := u^3 / (Real.exp u - 1)
def primitive (v : ℝ) : ℝ := ∫ u in (1:ℝ)..v, kernel u
def read (B : Band) (y : ℝ) : ℝ := primitive (B.b * y) - primitive (B.a * y)
def edge (a y : ℝ) : ℝ := kernel (a*y)*a
def slope (B : Band) (y : ℝ) : ℝ := edge B.b y - edge B.a y

lemma kc {u : ℝ} (h : 0 < u) : ContinuousAt kernel u := by
  unfold kernel
  have : Real.exp u - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr h)).ne'
  fun_prop

lemma ki {u : ℝ} (h : 0 < u) : IntervalIntegrable kernel volume 1 u := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  exact (kc ((lt_min one_pos h).trans_le hx.1)).continuousWithinAt

theorem read_eq (B : Band) {y : ℝ} (hy : 0 < y) :
    B.read y = ∫ u in B.a*y..B.b*y, kernel u :=
  intervalIntegral.integral_interval_sub_left (ki (mul_pos (B.pos.trans B.lt) hy))
    (ki (mul_pos B.pos hy))

lemma edge_deriv {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (fun x ↦ primitive (a*x)) (edge a y) y := by
  have h := mul_pos ha hy
  have hm : StronglyMeasurable kernel := by
    apply Measurable.stronglyMeasurable
    unfold kernel
    fun_prop
  have hp : HasDerivAt primitive (kernel (a*y)) (a*y) :=
    intervalIntegral.integral_hasDerivAt_right (ki h) hm.stronglyMeasurableAtFilter (kc h)
  simpa [edge,Function.comp_def] using! hp.comp y ((hasDerivAt_id' y).const_mul a)

theorem d_read (B : Band) {y : ℝ} (hy : 0 < y) :
    HasDerivAt B.read (B.slope y) y :=
  (edge_deriv (B.pos.trans B.lt) hy).sub (edge_deriv B.pos hy)

lemma bound (B : Band) {y : ℝ} (hy : 0 < y) :
    ‖B.read y‖ ≤ 24 * (B.b-B.a)/B.a := by
  have ha := B.pos
  have h := mul_lt_mul_of_pos_right B.lt hy
  rw [read_eq B hy]
  have key (u : ℝ) (hu : u ∈ uIoc (B.a*y) (B.b*y)) : ‖kernel u‖ ≤ 24/(B.a*y) := by
    rw [uIoc_of_le h.le] at hu
    have up := (mul_pos ha hy).trans hu.1
    have ep := sub_pos.mpr (Real.one_lt_exp_iff.mpr up)
    have sum := Real.sum_le_exp_of_nonneg up.le 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at sum
    have H : u^4 ≤ 24*(Real.exp u-1) := by linarith [sq_nonneg u, pow_pos up 3]
    rw [kernel,Real.norm_eq_abs,abs_of_pos (div_pos (pow_pos up _) ep),
      div_le_div_iff₀ ep (mul_pos ha hy)]
    nlinarith only [H, mul_le_mul_of_nonneg_left hu.1.le (pow_pos up 3).le]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const key).trans ?_
  rw [abs_of_pos (sub_pos.mpr h)]
  exact le_of_eq (by field_simp)

lemma mero (B : Band) (y : ℝ) : MeromorphicAt B.slope y := by
  have aux (a : ℝ) : MeromorphicAt (edge a) y := by
    have an : AnalyticAt ℝ (fun x ↦ a*x) y := analyticAt_const.mul analyticAt_id
    exact (an.pow 3).meromorphicAt.fun_div
      (an.rexp.sub analyticAt_const).meromorphicAt |>.fun_mul analyticAt_const.meromorphicAt
  exact (aux B.b).fun_sub (aux B.a)

lemma edge_decay {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Tendsto (fun y ↦ y^n * edge a y) atTop (𝓝 0) := by
  have hat : Tendsto (fun y : ℝ ↦ a*y) atTop atTop := tendsto_id.const_mul_atTop ha
  have hn := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n+3)).comp hat
  have hd := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hat)
  have hh := ((hn.div hd (by norm_num)).mul_const a).div_const (a^n)
  simp only [zero_div,zero_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  have ep := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha hy))
  simp only [edge,kernel, Pi.div_apply, Function.comp_apply,Real.exp_neg,pow_add,mul_pow]
  have he := Real.exp_pos (a*y)
  field_simp

lemma decay (B : Band) (n : ℕ) : Tendsto (fun y ↦ y^n * B.slope y) atTop (𝓝 0) := by
  simpa [slope,mul_sub] using (edge_decay (B.pos.trans B.lt) n).sub (edge_decay B.pos n)
end Band
end ThermalLight

