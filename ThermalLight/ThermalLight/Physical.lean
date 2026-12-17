import ThermalLight.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.PSeries

noncomputable section
namespace ThermalLight

/-- A positive two-temperature mixture realizing the first and third
temperature factors a,b with unit second moment. This is the algebraic
construction, independent of the numerical zeta estimates in the note. -/
theorem pair_exists {a b : ℝ} (h0 : 0 < a) (ha : a < 1) (hb : 1 < a*b) :
    ∃ m : Blend 1, m.factor 1 = a ∧ m.factor 3 = b := by
  have ha2 : 0 < 1 - a^2 := by nlinarith
  let s := (b - a)/(1 - a^2)
  let d := s*a - 1
  have hs : s * (1 - a^2) = b - a := div_mul_cancel₀ _ ha2.ne'
  have hd : 0 < d := by
    apply pos_of_mul_pos_left _ ha2.le
    have : d*(1-a^2) = a*b-1 := by
      dsimp only [d]
      linear_combination a * hs
    linarith
  have hsa : a < s := by
    apply lt_of_mul_lt_mul_right _ h0.le
    dsimp only [d] at hd
    nlinarith
  let p := fun t : ℝ ↦ t^2 - s*t + d
  have cont : Continuous p := by unfold p; fun_prop
  have p0 : 0 < p 0 := by simpa [p] using hd
  have pa : p a < 0 := by dsimp [p, d]; linarith
  have ps : 0 < p s := by dsimp [p]; nlinarith
  obtain ⟨x, hx, px⟩ := intermediate_value_Icc' h0.le cont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (p a) (p 0) from ⟨pa.le,p0.le⟩)
  obtain ⟨y, hy, py⟩ := intermediate_value_Icc hsa.le cont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (p a) (p s) from ⟨pa.le,ps.le⟩)
  have x0 : 0 < x := hx.1.lt_of_ne (by intro e; rw [← e] at px; exact p0.ne px.symm)
  have xa : x < a := hx.2.lt_of_ne (by intro e; rw [e] at px; exact pa.ne px)
  have ay : a < y := hy.1.lt_of_ne (by intro e; rw [← e] at py; exact pa.ne py)
  have xy : 0 < y - x := sub_pos.mpr (xa.trans ay)
  let u := (y-a)/(y-x)
  let v := (a-x)/(y-x)
  have hu : 0 < u := div_pos (sub_pos.mpr ay) xy
  have hv : 0 < v := div_pos (sub_pos.mpr xa) xy
  have mass : u+v = 1 := by dsimp [u,v]; field_simp; ring
  have mean : u*x+v*y = a := by dsimp [u,v]; field_simp; ring
  dsimp only [p] at px py
  have second : u*x^2+v*y^2 = 1 := by
    have e : d = s*a - 1 := rfl
    linear_combination u*px + v*py + s*mean - d*mass - e
  have third : u*x^3+v*y^3 = b := by
    have e : d = s*a - 1 := rfl
    linear_combination u*x*px + v*y*py + s*second - d*mean + hs - a*e
  let m : Blend 1 := {
    w := ![u,v]
    t := ![x,y]
    wpos := by intro i; fin_cases i <;> simp [hu, hv]
    tpos := by intro i; fin_cases i <;> simp [x0, h0.trans ay]
    mass := by simpa [Fin.sum_univ_two] using mass
    rms := by simpa [Fin.sum_univ_two] using second
  }
  exact ⟨m, by simpa [m, Blend.factor, Fin.sum_univ_two] using mean,
    by simpa [m, Blend.factor, Fin.sum_univ_two] using third⟩

namespace Blend
variable {n : ℕ} (b : Blend n)

/-- For RMS-normalized temperatures this is the relative variance of T²,
and equals 200 Q₄ / 441 − 1 using the fourth-moment formula. -/
def spread := b.factor 4 - 1

theorem spread_eq : b.spread = ∑ i, b.w i * (b.t i ^ 2 - 1)^2 := by
  calc
    b.spread = (∑ i, b.w i * b.t i ^ 4) - 2*(∑ i, b.w i * b.t i ^ 2) + ∑ i, b.w i := by
      rw [b.rms, b.mass, spread, factor]; ring
    _ = _ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (by intros; ring)

theorem spread_nonneg : 0 ≤ b.spread := by
  rw [b.spread_eq]
  exact Finset.sum_nonneg (fun i _ ↦ mul_nonneg (b.wpos i).le (sq_nonneg _))

/-- A lower bound on the ratio of the highest and lowest temperatures.
In fact any positive enclosing interval suffices. -/
theorem range_lower_bound {l u : ℝ} (hl : 0 < l)
    (bounds : ∀ i, l ≤ b.t i ∧ b.t i ≤ u) :
    Real.sqrt (1+b.spread) + Real.sqrt b.spread ≤ u/l := by
  have lu := (bounds 0).1.trans (bounds 0).2
  have hu := hl.trans_le lu
  have hs := b.spread_nonneg
  have point (i : Fin (n+1)) : b.w i * b.t i^4 ≤
      (u^2+l^2)*(b.w i * b.t i^2) - u^2*l^2*b.w i := by
    have a := (sq_le_sq₀ hl.le (b.tpos i).le).mpr (bounds i).1
    have c := (sq_le_sq₀ (b.tpos i).le hu.le).mpr (bounds i).2
    have e := mul_nonneg (b.wpos i).le (mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr c))
    nlinarith only [e]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ point i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, b.rms, b.mass] at sum
  change b.factor 4 ≤ _ at sum
  have core : (2*u*l)^2 * (1+b.spread) ≤ (u^2+l^2)^2 := by
    unfold spread
    nlinarith only [mul_le_mul_of_nonneg_left sum (sq_nonneg (2*u*l)),
      sq_nonneg (u^2+l^2 - 2*u^2*l^2)]
  have hsum : 2*u*l * Real.sqrt (1+b.spread) ≤ u^2+l^2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact core
  have hdiff : 2*u*l * Real.sqrt b.spread ≤ u^2-l^2 := by
    apply (sq_le_sq₀ (by positivity)
      (sub_nonneg.mpr ((sq_le_sq₀ hl.le hu.le).mpr lu))).mp
    rw [mul_pow, Real.sq_sqrt hs]
    nlinarith only [core]
  apply (le_div_iff₀ hl).mpr
  apply le_of_mul_le_mul_left _ (show 0 < 2*u by positivity)
  nlinarith only [hsum, hdiff]

private theorem zeta_eight : riemannZeta 8 = (Real.pi : ℂ)^8 / 9450 := by
  have h3 := bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide)
  have h5 := bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide)
  have h7 := bernoulli_eq_zero_of_odd (by decide : Odd 7) (by decide)
  have s5 := sum_bernoulli 5
  have s7 := sum_bernoulli 7
  have s9 := sum_bernoulli 9
  norm_num [Finset.sum_range_succ, Nat.choose, h3, h5, h7, bernoulli_one,
    bernoulli_two] at s5 s7 s9
  have hb : bernoulli 8 = -1/30 := by linarith
  have h := riemannZeta_two_mul_nat (k := 4) (by decide)
  norm_num [hb, Nat.factorial] at h
  rw [h]
  ring

/-- The actual fourth spectral moment in the closed Planck formula. -/
theorem fourth_moment : b.moment 4 = 441/200 * ((1 + b.spread : ℝ) : ℂ) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have sq : Real.sqrt (21/40) ^ 4 = (21/40 : ℝ)^2 := by
    rw [show 4 = 2*2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [moment, scale, sq, spread, show 1 + (b.factor 4 - 1) = b.factor 4 by ring, show ((4 : ℕ) : ℂ) + 4 = 8 by norm_num,
    zeta_eight]
  norm_num [Nat.factorial]
  field_simp
  ring

end Blend
section PairExample
open Filter
open scoped Topology

/-- Simple bounds suffice to place both target moments in the feasible
range. The estimate for k ≥ 5 uses the telescoping tail 1/(8n(n-1)). -/
private theorem zeta_window (k : ℕ) (hk : 5 ≤ k) :
    ∃ z : ℝ, riemannZeta (k : ℂ) = (z : ℂ) ∧ 1 ≤ z ∧ z ≤ 9/8 := by
  let f := fun i : ℕ ↦ 1 / (i : ℝ)^k
  have pos (i : ℕ) : 0 ≤ f i := by unfold f; positivity
  have su : Summable f := Real.summable_one_div_nat_pow.mpr (by omega)
  refine ⟨∑' i, f i, ?_, ?_, ?_⟩
  · rw [zeta_nat_eq_tsum_of_gt_one (by omega : 1 < k), Complex.ofReal_tsum]
    simp [f]
  · simpa [f] using su.le_tsum 1 (fun i _ ↦ pos i)
  · have step (m : ℕ) : f (m+2) ≤ 1/(8*((m:ℝ)+1)) - 1/(8*((m:ℝ)+2)) := by
      have q : 1 ≤ (m:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have h8 : (8:ℝ) ≤ ((m:ℝ)+2)^3 := by
        have he : (2:ℝ) ≤ (m:ℝ)+2 := by simp
        linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he 3]
      have hden : 8*((m:ℝ)+1)*((m:ℝ)+2) ≤ ((m:ℝ)+2)^k := by
        refine le_trans ?_ (pow_le_pow_right₀ q hk)
        calc
          _ ≤ ((m:ℝ)+2)^3*((m:ℝ)+2)*((m:ℝ)+2) := by gcongr; linarith
          _ = _ := by ring
      dsimp only [f]
      push_cast
      calc
        _ ≤ 1/(8*((m:ℝ)+1)*((m:ℝ)+2)) := one_div_le_one_div_of_le (by positivity) hden
        _ = _ := by field_simp; ring
    have partialSum (m : ℕ) :
        (∑ i ∈ Finset.range (m+2), f i) ≤ 9/8 - 1/(8*((m:ℝ)+1)) := by
      induction m with
      | zero => norm_num [Finset.sum_range_succ, f, zero_pow (by omega : k ≠ 0)]
      | succ m ih =>
        rw [show m.succ+2 = (m+2)+1 by omega, Finset.sum_range_succ]
        push_cast
        rw [show (m:ℝ)+1+1 = (m:ℝ)+2 by ring]
        linarith [step m]
    apply le_of_tendsto su.hasSum.tendsto_sum_nat
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (partialSum m).trans (sub_le_self _ (by positivity))

/-- Exact realization of Q₁ = 4/5 and Q₃ = 2. No decimal inputs. -/
theorem exact_pair : ∃ m : Blend 1, m.moment 1 = 4/5 ∧ m.moment 3 = 2 := by
  obtain ⟨z5, hz5, lo5, hi5⟩ := zeta_window 5 (by decide)
  obtain ⟨z7, hz7, lo7, hi7⟩ := zeta_window 7 (by decide)
  let q := Blend.scale 1 * z5 / Real.pi^5
  let r := Blend.scale 3 * z7 / Real.pi^7
  have z5p : 0 < z5 := by linarith
  have z7p : 0 < z7 := by linarith
  have pp := Real.pi_pos
  have low : (0.72 : ℝ) ≤ Real.sqrt (21/40) := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr
    norm_num
  have high : Real.sqrt (21/40) ≤ (0.73 : ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    norm_num
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 21)] at low high
  have lower : 4/5 < q := by
    apply (lt_div_iff₀ (by positivity : 0 < Real.pi^5)).mpr
    norm_num [Blend.scale]
    calc
      _ ≤ (4/5:ℝ)*3.15^5 := by gcongr; exact Real.pi_lt_d2.le
      _ < 360 * (0.72:ℝ) * 1 := by norm_num
      _ ≤ _ := by gcongr
  have upper : q < 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < Real.pi^5)).mpr
    norm_num [Blend.scale]
    calc
      _ ≤ 360 * (0.73:ℝ) * (9/8) := by gcongr
      _ < (3.14:ℝ)^5 := by norm_num
      _ ≤ _ := by gcongr; exact Real.pi_gt_d2.le
  have upper' : r < 8/5 := by
    apply (div_lt_iff₀ (by positivity : 0 < Real.pi^7)).mpr
    norm_num [Blend.scale]
    calc
      _ ≤ 10800 * (0.73:ℝ)^3 * (9/8) := by gcongr
      _ < (8/5:ℝ)*3.14^7 := by norm_num
      _ ≤ _ := by gcongr; exact Real.pi_gt_d2.le
  have hq : 0 < q := by linarith
  have hr : 0 < r := div_pos (mul_pos (Blend.scale_pos _) z7p) (by positivity)
  have ab : 1 < (4/5 / q) * (2/r) := by
    rw [div_mul_div_comm, lt_div_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right upper hr]
  obtain ⟨m, ma, mb⟩ := pair_exists (by positivity : 0 < 4/5 / q)
    ((div_lt_one hq).mpr lower) ab
  have e1 : m.moment 1 = ((m.factor 1*q : ℝ) : ℂ) := by
    unfold Blend.moment q
    rw [show ((1:ℕ):ℂ)+4 = ((5:ℕ):ℂ) by norm_num, hz5]
    push_cast
    ring
  have e3 : m.moment 3 = ((m.factor 3*r : ℝ) : ℂ) := by
    unfold Blend.moment r
    rw [show ((3:ℕ):ℂ)+4 = ((7:ℕ):ℂ) by norm_num, hz7]
    push_cast
    ring
  refine ⟨m, ?_, ?_⟩
  · rw [e1, ma, div_mul_cancel₀ _ hq.ne']
    norm_num
  · rw [e3, mb, div_mul_cancel₀ _ hr.ne']
    norm_num

end PairExample

end ThermalLight

