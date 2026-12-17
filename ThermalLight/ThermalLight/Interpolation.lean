import Mathlib

/-! Small perturbations satisfying countably many dense requirements.
A limit of rational numbers need not be rational. Here the values of
each previously fixed functional remain exactly constant. -/
noncomputable section
open Filter Set
open scoped Topology

namespace ThermalLight

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Realize adaptively chosen dense sets, retaining all baseline readings
and all coordinates set at earlier stages. -/
theorem dense_interpolation {ι : Type} (F : ι → E →L[ℝ] ℝ) (L : ℕ → E →L[ℝ] ℝ)
    (directions : ∀ n, ∃ v, (∀ i, F i v = 0) ∧ (∀ i < n, L i v = 0) ∧ L n v ≠ 0)
    (D : Set ℝ → Set ℝ) (hd : ∀ s : Set ℝ, s.Finite → Dense (D s))
    (a : E) {ε : ℝ} (he : 0 < ε) :
    ∃ b : E, dist a b < ε ∧ (∀ i, F i b = F i a) ∧
      ∀ n, L n b ∈ D ((fun i ↦ L i b) '' Iio n) := by
  choose v hv hf hn using directions
  let scale := fun (n : ℕ) (x : E) (r : ℝ) ↦ (r - L n x) / L n (v n)
  let change := fun n x r ↦ x + scale n x r • v n
  have step (n : ℕ) (x : E) :
      ∃ y : E, dist x y ≤ ε/4 * (1/2:ℝ)^n ∧ (∀ i, F i y = F i x) ∧
        (∀ i < n, L i y = L i x) ∧ L n y ∈ D ((fun i ↦ L i x) '' Iio n) := by
    have cont : Continuous (change n x) := by
      unfold change scale
      fun_prop (disch := exact hn n)
    have center : change n x (L n x) = x := by simp [change,scale]
    have mem : {r | dist x (change n x r) < ε/4 * (1/2:ℝ)^n} ∈ 𝓝 (L n x) := by
      exact (isOpen_lt (continuous_const.dist cont) continuous_const).mem_nhds
        (show dist x (change n x (L n x)) < _ by rw [center,dist_self]; positivity)
    obtain ⟨r,hr,hr'⟩ := (hd _ ((finite_Iio n).image fun i ↦ L i x)).inter_nhds_nonempty mem
    refine ⟨change n x r, LT.lt.le hr', ?_, ?_, ?_⟩
    · intro i
      simp [change,hv]
    · intro i hi
      simp [change,hf n i hi]
    · simpa [change,scale,smul_eq_mul,div_mul_cancel₀ _ (hn n)] using hr
  choose move hdist hfix hprev hgoal using step
  let u : ℕ → E := fun n ↦ Nat.rec a move n
  have ds (n : ℕ) : dist (u n) (u (n+1)) ≤ ε/4 * (1/2:ℝ)^n := hdist n (u n)
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2:ℝ) (ε/4) (by norm_num) ds)
  have stable (G : E →L[ℝ] ℝ) (m : ℕ)
      (h : ∀ k ≥ m, G (u (k+1)) = G (u k)) : G b = G (u m) := by
    apply tendsto_nhds_unique (G.continuous.continuousAt.tendsto.comp hb)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop m] with n hn'
    change G (u m) = G (u n)
    induction n, hn' using Nat.le_induction with
    | base => rfl
    | succ k hmk ih => exact ih.trans (h k hmk).symm
  refine ⟨b, ?_, fun i ↦ stable (F i) 0 (fun k _ ↦ hfix k (u k) i), ?_⟩
  · have bnd := dist_le_of_le_geometric_of_tendsto₀ (1/2:ℝ) (ε/4) (by norm_num) ds hb
    exact lt_of_le_of_lt bnd (by rw [div_lt_iff₀ (by norm_num)]; linarith)
  · intro n
    have images : (fun i ↦ L i b) '' Iio n = (fun i ↦ L i (u n)) '' Iio n :=
      Set.image_congr (fun i hi ↦ stable (L i) n
        (fun k hnk ↦ hprev k (u k) i (lt_of_lt_of_le hi hnk)))
    rw [images,stable (L n) (n+1) (fun k hnk ↦ hprev k (u k) n hnk)]
    exact hgoal n (u n)
end

def avoid (s : Set ℝ) : Set ℝ := {x | IsAlgebraic (Algebra.adjoin ℚ s) x}ᶜ

lemma avoid_dense (s : Set ℝ) (hs : s.Finite) : Dense (avoid s) := by
  have : Countable ↥(Algebra.adjoin ℚ s) := by
    have : Countable ↥s := hs.countable.to_subtype
    rw [Algebra.adjoin_eq_range]
    exact Function.Surjective.countable (AlgHom.rangeRestrict_surjective _)
  exact (Algebraic.countable (Algebra.adjoin ℚ s) ℝ).dense_compl ℝ

theorem independent_of_avoid (x : ℕ → ℝ) (h : ∀ n, x n ∈ avoid (x '' Iio n)) :
    AlgebraicIndependent ℚ x := by
  have hpre (n : ℕ) : AlgebraicIndepOn ℚ x (Iio n) := by
    induction n with
    | zero =>
      rw [show Iio (0:ℕ) = ∅ by ext; simp]
      exact algebraicIndependent_empty_type_iff.mpr (algebraMap ℚ ℝ).injective
    | succ n ih =>
      rw [show Iio (n+1) = insert n (Iio n) by ext; simp]
      exact (AlgebraicIndepOn.insert_iff (by simp : n ∉ Iio n)).mpr ⟨ih,h n⟩
  apply algebraicIndependent_of_finite_type
  intro t ht
  obtain ⟨m,hm⟩ := ht.bddAbove
  exact (hpre (m+1)).mono (fun i hi ↦ Nat.lt_succ_of_le (hm hi))

end ThermalLight

