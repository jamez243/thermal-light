import ThermalLight.Zeros

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace ThermalLight

abbrev Temp := Ioi (0:ℝ)
abbrev Weight := BoundedContinuousFunction Temp ℝ
def power (k : ℕ) (t : Temp) := t.val ^ k
def reading (B : Band) (t : Temp) := B.read t.val⁻¹

lemma reading_cont (B : Band) : Continuous (reading B) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hp : 0 < t.val := t.property
  exact (B.d_read (inv_pos.mpr hp)).continuousAt.comp (f := fun s : Temp ↦ s.val⁻¹)
    (continuous_subtype_val.continuousAt.inv₀ hp.ne')

lemma reading_int (μ : Measure Temp) [IsFiniteMeasure μ] (B : Band) :
    Integrable (reading B) μ := by
  apply (integrable_const (24 * (B.b-B.a)/B.a : ℝ)).mono' (reading_cont B).aestronglyMeasurable
  exact Eventually.of_forall fun t ↦ B.bound (inv_pos.mpr t.property)

section
variable {μ : Measure Temp} {f : Temp → ℝ}

lemma weighted_int (hf : Integrable f μ) (w : Weight) :
    Integrable (fun t ↦ f t * w t) μ :=
  hf.mul_bdd w.continuous.aestronglyMeasurable (Eventually.of_forall w.norm_coe_le_norm)

/-- A test function acts continuously on bounded continuous densities. -/
def test (μ : Measure Temp) (f : Temp → ℝ) (hf : Integrable f μ) : Weight →L[ℝ] ℝ :=
  LinearMap.mkContinuous {
    toFun := fun w : Weight ↦ ∫ t, f t * w t ∂μ
    map_add' := by
      intro x y
      simp only [BoundedContinuousFunction.add_apply,mul_add]
      exact integral_add (weighted_int hf x) (weighted_int hf y)
    map_smul' := by
      intro a x
      simp only [BoundedContinuousFunction.smul_apply,smul_eq_mul,RingHom.id_apply,
        mul_left_comm (f _) a,integral_const_mul]
  } (∫ t, ‖f t‖ ∂μ) (by
    intro w
    change ‖∫ t, f t * w t ∂μ‖ ≤ _
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_mul_const]
    exact integral_mono (weighted_int hf w).norm (hf.norm.mul_const _)
      (fun t ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (w.norm_coe_le_norm t) (norm_nonneg _)))

/-- A continuous integrable function invisible to every bounded continuous
weight must vanish everywhere on the support. -/
lemma null_support (hf : Integrable f μ) (hc : Continuous f)
    (h : ∀ w : Weight, (∫ t, f t * w t ∂μ) = 0) :
    ∀ t ∈ μ.support, f t = 0 := by
  let w : Weight := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t ↦ f t / (1+|f t|)) (by fun_prop (disch := intros; positivity)) 1 (by
      intro t
      rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < 1+|f t|)]
      exact (div_le_one (by positivity)).mpr (by linarith))
  have nn : 0 ≤ (fun t ↦ f t * w t) := by
    intro t
    change 0 ≤ f t * (f t / (1+|f t|))
    rw [← mul_div_assoc, ← sq]
    positivity
  have hae := (integral_eq_zero_iff_of_nonneg nn (weighted_int hf w)).mp (h w)
  have hs : μ.support ⊆ {t | f t * w t = 0} :=
    Measure.support_subset_of_isClosed (isClosed_eq (hc.mul w.continuous) continuous_const) hae
  intro t ht
  by_contra hn
  exact (mul_ne_zero hn (div_ne_zero hn (by positivity : (1+|f t|) ≠ 0))) (hs ht)

/-- Separate the new test from all previously frozen measurements. -/
lemma perturb {α : Type} [Fintype α] (hf : Integrable f μ) (hc : Continuous f)
    (g : α → Temp → ℝ) (gi : ∀ a, Integrable (g a) μ) (gc : ∀ a, Continuous (g a))
    (sep : ∀ c : α → ℝ, ¬∀ t ∈ μ.support, f t = ∑ a, c a * g a t) :
    ∃ w : Weight, (∀ a, test μ (g a) (gi a) w = 0) ∧ test μ f hf w ≠ 0 := by
  classical
  by_contra! h
  let L := fun a ↦ (test μ (g a) (gi a)).toLinearMap
  have hk : (⨅ a, LinearMap.ker (L a)) ≤ (test μ f hf).toLinearMap.ker := by
    intro w hw
    exact h w (fun a ↦ (Submodule.mem_iInf _).mp hw a)
  obtain ⟨c,eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (mem_span_of_iInf_ker_le_ker hk)
  apply sep c
  let r := fun t ↦ f t - ∑ a, c a * g a t
  have ri : Integrable r μ := hf.sub (integrable_finsetSum _ fun a _ ↦ (gi a).const_mul _)
  have rc : Continuous r := hc.sub (continuous_finsetSum _ fun a _ ↦ continuous_const.mul (gc a))
  suffices ∀ t ∈ μ.support, r t = 0 from fun t ht ↦ sub_eq_zero.mp (this t ht)
  apply null_support ri rc
  intro w
  have e := DFunLike.congr_fun eq w
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at e
  change (∑ i, c i * ∫ t, g i t * w t ∂μ) = (∫ t, f t * w t ∂μ) at e
  simp only [r,sub_mul,Finset.sum_mul,mul_assoc]
  have wi := fun i ↦ (weighted_int (gi i) w).const_mul (c i)
  rw [integral_sub (weighted_int hf w) (integrable_finsetSum _ fun i _ ↦ wi i),
    integral_finsetSum _ (fun i _ ↦ wi i)]
  simp only [integral_const_mul, e, sub_self]
end

/-- Extract a direction without assuming that the bands are mutually independent. -/
theorem new_direction {ι κ : Type} [Fintype ι] [Fintype κ]
    {μ : Measure Temp} [IsFiniteMeasure μ] (hs : μ.support.Infinite)
    (hm : ∀ k, Integrable (power k) μ)
    (B : ι → Band) (k : κ → ℕ) (j : ℕ) (hj : 0 < j)
    (hk : ∀ i, k i ≤ j+2 ∧ k i ≠ j) :
    ∃ u : Weight, (∀ i, test μ (power (k i)) (hm _) u = 0) ∧
      (∀ i, test μ (reading (B i)) (reading_int μ _) u = 0) ∧
      test μ (power j) (hm j) u ≠ 0 := by
  let g : (κ ⊕ ι) → Temp → ℝ := Sum.elim (power ∘ k) (reading ∘ B)
  have gi : ∀ a, Integrable (g a) μ := by
    rintro (i|i)
    · exact hm _
    · exact reading_int μ _
  have gc : ∀ a, Continuous (g a) := by
    rintro (i|i)
    · exact continuous_subtype_val.pow _
    · exact reading_cont _
  have sep (c : (κ ⊕ ι) → ℝ) : ¬∀ t ∈ μ.support, power j t = ∑ a, c a * g a t := by
    intro he
    have inj : Function.Injective (fun t : Temp ↦ t.val⁻¹) :=
      fun _ _ e ↦ Subtype.ext (inv_injective e)
    apply (hs.image inj.injOn).not_finite
    refine (band_separation B (c ∘ Sum.inr) k (c ∘ Sum.inl) j hj hk).subset ?_
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨inv_pos.mpr t.property, ?_⟩
    simpa [g,Fintype.sum_sum_type,power,reading] using he t ht
  obtain ⟨u, hu, hn⟩ := perturb (hm j) (continuous_subtype_val.pow j) g gi gc sep
  exact ⟨u, fun i ↦ hu (.inl i), fun i ↦ hu (.inr i), hn⟩

end ThermalLight

