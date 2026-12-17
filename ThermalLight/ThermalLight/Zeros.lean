import ThermalLight.Band

noncomputable section
open Set Filter Polynomial
open scoped Topology
namespace ThermalLight

/-- Infinitely many distinct positive zeros force infinitely many zeros
of any positive-axis derivative, by Rolle's theorem between successive zeros. -/
lemma rolle_infinite {f g : ℝ → ℝ} (d : ∀ x > 0, HasDerivAt f (g x) x)
    (h : {x | 0 < x ∧ f x = 0}.Infinite) : {x | 0 < x ∧ g x = 0}.Infinite := by
  let Z := {x | 0 < x ∧ f x = 0}
  have : Infinite Z := h.to_subtype
  have between (a b : ↥Z) (ha : a < b) : ∃ c, (a : ℝ) < c ∧ c < b ∧ g c = 0 := by
    have hc : ContinuousOn f (Icc a.val b.val) :=
      fun _ hx ↦ (d _ (a.property.1.trans_le hx.1)).continuousAt.continuousWithinAt
    obtain ⟨c,⟨l,u⟩,v⟩ := exists_hasDerivAt_eq_zero (f' := g) (show a.val < b.val from ha)
      hc (a.property.2.trans b.property.2.symm) (fun x hx ↦ d x (a.property.1.trans hx.1))
    exact ⟨c,l,u,v⟩
  obtain ⟨v,hv|hv⟩ := Infinite.exists_strictMono_or_strictAnti ↥Z
  · choose c hc using fun n ↦ between (v n) (v (n+1)) (hv (Nat.lt_succ_self n))
    have hm : StrictMono c := strictMono_nat_of_lt_succ fun n ↦ (hc n).2.1.trans (hc (n+1)).1
    exact (infinite_range_of_injective hm.injective).mono (by
      rintro _ ⟨n,rfl⟩; exact ⟨(v n).property.1.trans (hc n).1,(hc n).2.2⟩)
  · choose c hc using fun n ↦ between (v (n+1)) (v n) (hv (Nat.lt_succ_self n))
    have hm : StrictAnti c := strictAnti_nat_of_succ_lt fun n ↦ (hc (n+1)).2.1.trans (hc n).1
    exact (infinite_range_of_injective hm.injective).mono (by
      rintro _ ⟨n,rfl⟩; exact ⟨(v (n+1)).property.1.trans (hc n).1,(hc n).2.2⟩)

/-- Clear any possible pole at zero by using the meromorphic identity
principle on the whole real line, then use compactness. -/
lemma finite_positive_zeros {g : ℝ → ℝ} (hm : MeromorphicOn g univ)
    (hne : ∀ᶠ x in atTop, g x ≠ 0) : {x | 0 < x ∧ g x = 0}.Finite := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp hne
  have hfirst : meromorphicOrderAt g (r+1) ≠ ⊤ :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hm _ trivial)).mpr
      (eventually_nhdsWithin_of_eventually_nhds
        ((lt_mem_nhds (show r < r+1 by linarith) : ∀ᶠ z in 𝓝 (r+1), r < z).mono
          fun z hz ↦ hr z hz.le))
  have hu := hm.eventually_codiscreteWithin_apply_ne_zero
    (fun _ hx ↦ hm.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ _) hx hfirst)
  have hfin := (isCompact_Icc (a := 0) (b := r)).finite_sdiff_of_mem_codiscreteWithin
    (s := {x | g x ≠ 0}) (hu.filter_mono (codiscreteWithin_mono (subset_univ _)))
  refine hfin.subset fun x hx ↦ ⟨⟨hx.1.le, ?_⟩, fun h ↦ h hx.2⟩
  exact le_of_not_gt fun he ↦ hr x he.le hx.2

/-- The derivative of y ↦ (1/y)^k on the positive axis. -/
def powerSlope (k : ℕ) (y : ℝ) := -(k:ℝ) / y^(k+1)

lemma dp (k : ℕ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x : ℝ ↦ x⁻¹^k) (powerSlope k y) y := by
  have h := hasDerivAt_zpow (-(k:ℤ)) y (.inl hy.ne')
  rw [show -(k:ℤ) - 1 = -((k+1:ℕ):ℤ) by omega] at h
  simpa only [powerSlope, zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast, inv_pow, div_eq_mul_inv] using h

lemma scaled_power {k j : ℕ} (hk : k ≤ j+2) {y : ℝ} (hy : 0 < y) :
    y^(j+3) * powerSlope k y = -(k:ℝ) * y^(j+2-k) := by
  rw [powerSlope, show j+3 = (j+2-k)+(k+1) by omega, pow_add]
  field_simp

/-- No combination of previous powers and finitely many band readings
reproduces a new positive power at infinitely many inverse temperatures.
The previous powers can include 2 when the new order is 1. -/
theorem band_separation {ι κ : Type} [Fintype ι] [Fintype κ]
    (B : ι → Band) (d : ι → ℝ) (k : κ → ℕ) (c : κ → ℝ)
    (j : ℕ) (hj : 0 < j) (hk : ∀ i, k i ≤ j+2 ∧ k i ≠ j) :
    {y : ℝ | 0 < y ∧ y⁻¹^j = (∑ i, c i * y⁻¹^(k i)) + ∑ i, d i * (B i).read y}.Finite := by
  classical
  let f := fun y : ℝ ↦ y⁻¹^j - ((∑ i, c i * y⁻¹^(k i)) + ∑ i, d i * (B i).read y)
  let g := fun y : ℝ ↦ powerSlope j y - ((∑ i, c i * powerSlope (k i) y) +
    ∑ i, d i * (B i).slope y)
  have diff (y : ℝ) (hy : 0 < y) : HasDerivAt f (g y) y := by
    exact (dp j hy).sub ((HasDerivAt.fun_sum (fun i _ ↦ (dp (k i) hy).const_mul (c i))).add
      (HasDerivAt.fun_sum fun i _ ↦ ((B i).d_read hy).const_mul (d i)))
  have mer : MeromorphicOn g univ := by
    intro y _
    have pc (m : ℕ) : MeromorphicAt (powerSlope m) y :=
      analyticAt_const.meromorphicAt.fun_div (analyticAt_id.meromorphicAt.fun_pow _)
    exact (pc j).fun_sub ((MeromorphicAt.fun_sum fun i _ ↦
      analyticAt_const.meromorphicAt.fun_mul (pc (k i))).fun_add
        (MeromorphicAt.fun_sum fun i _ ↦ analyticAt_const.meromorphicAt.fun_mul ((B i).mero y)))
  let p : ℝ[X] := monomial 2 (-(j:ℝ)) -
    ∑ i, monomial (j+2-k i) (c i * (-(k i:ℝ)))
  have coeff : p.coeff 2 = -(j:ℝ) := by
    have h0 : (∑ i, (monomial (j+2-k i) (c i * (-(k i:ℝ)))).coeff 2) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have he := hk i
        simp [coeff_monomial, show j+2-k i ≠ 2 by omega]
    unfold p
    rw [coeff_sub,finsetSum_coeff,h0]
    simp
  have deg : 0 < p.degree := natDegree_pos_iff_degree_pos.mp
    (lt_of_lt_of_le (by decide : 0 < 2) (le_natDegree_of_ne_zero (by rw [coeff]; simp [hj.ne'])))
  let e := fun y : ℝ ↦ ∑ i, d i * (y^(j+3) * (B i).slope y)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using tendsto_finsetSum Finset.univ
      (fun i _ ↦ ((B i).decay (j+3)).const_mul (d i))
  have split (y : ℝ) (hy : 0 < y) : y^(j+3) * g y = p.eval y - e y := by
    dsimp only [g,p,e]
    rw [mul_sub, mul_add, scaled_power (by omega : j ≤ j+2) hy, eval_sub, eval_monomial,
      eval_finsetSum, Finset.mul_sum, Finset.mul_sum]
    have step (i) : y^(j+3) * (c i * powerSlope (k i) y) =
        (monomial (j+2-k i) (c i * (-(k i:ℝ)))).eval y := by
      rw [mul_left_comm, scaled_power (hk i).1 hy, eval_monomial, mul_assoc]
    simp only [step, show j+2-j = 2 by omega, mul_left_comm (y^(j+3)) (d _), sub_add_eq_sub_sub]
  have hne : ∀ᶠ y in atTop, g y ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0:ℝ), (p.abs_tendsto_atTop deg).eventually
      (eventually_gt_atTop 1), he.abs.eventually_lt_const (by simp : |(0:ℝ)| < 1)]
      with y hy h1 h2
    intro hn
    have v := split y hy
    rw [hn,mul_zero,eq_comm,sub_eq_zero] at v
    change 1 < |p.eval y| at h1
    rw [v] at h1
    exact (not_lt_of_ge h1.le) h2
  by_contra h
  apply (rolle_infinite diff _).not_finite (finite_positive_zeros mer hne)
  exact fun fin ↦ h (fin.subset fun _ hx ↦ ⟨hx.1, sub_eq_zero.mpr hx.2⟩)

end ThermalLight

