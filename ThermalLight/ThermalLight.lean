import ThermalLight.Finite
import ThermalLight.Physical
import ThermalLight.Hidden
import ThermalLight.Rank
import ThermalLight.Infinite

namespace ThermalLight

/-- The two-source bound is attained at explicit rational targets.
The fifth moment of this same blend is transcendental. -/
theorem sharp_pair (H : OddZetaIndependence) :
    ∃ m : Blend 1, m.moment 1 = 4/5 ∧ m.moment 3 = 2 ∧
      Transcendental ℚ (m.moment 5) := by
  obtain ⟨m,h1,h3⟩ := exact_pair
  refine ⟨m,h1,h3,two_source_fifth H m ?_ ?_⟩
  · rw [h1]
    convert isAlgebraic_ratCast ℚ (A := ℂ) (4/5) using 1
    norm_num
  · rw [h3]
    simpa using isAlgebraic_natCast (R := ℚ) (A := ℂ) 2

open Set

/-- If the algebraic count reaches its bound, every finite tuple of
distinct remaining odd orders gives algebraically independent values. -/
theorem saturation (H : OddZetaIndependence) {n : ℕ} (b : Blend n)
    (s : Finset ℕ) (hs : s.card = 2*n)
    (ha : ∀ k ∈ s, IsAlgebraic ℚ (b.moment (2*k+1))) :
    AlgebraicIndependent ℚ (fun k : {k : ℕ // k ∉ s} ↦ b.moment (2*k.val+1)) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro t ht
  let J := Subtype.val '' t
  have hj : J.Finite := ht.image _
  have hj' : Disjoint (s : Set ℕ) J := by
    apply Set.disjoint_left.mpr
    rintro k hk ⟨i,_,rfl⟩
    exact i.property hk
  let U := (s : Set ℕ) ∪ J
  have hu : U.Finite := s.finite_toSet.union hj
  let f := fun k : ℕ ↦ b.moment (2*k+1)
  obtain ⟨I,hI,hi,hle⟩ := independent_subset H b hu.toFinset
  have sub : I ⊆ f '' J := by
    intro x hx
    have h := hI hx
    rw [observed,hu.coe_toFinset] at h
    obtain ⟨k,hk,rfl⟩ := h
    rcases hk with hks | hkj
    · exact False.elim (hi.transcendental ⟨_,hx⟩ (ha k hks))
    · exact ⟨k,hkj,rfl⟩
  rw [← hu.encard_eq_coe_toFinset_card, encard_union_eq hj',
    encard_coe_eq_coe_finsetCard, hs, Nat.cast_mul] at hle
  have lower : J.encard ≤ I.encard := (ENat.add_le_add_iff_left (by rw [← Nat.cast_mul]; exact ENat.natCast_ne_top _)).mp hle
  have upper := encard_image_le f J
  have eq := (hj.image f).eq_of_subset_of_encard_le' sub (upper.trans lower)
  have inj := hj.injOn_of_encard_image_eq (le_antisymm upper (lower.trans (encard_mono sub)))
  have mem (i : ↥t) : i.val.val ∈ J := ⟨i.val,i.property,rfl⟩
  let g : ↥t → ↥I := fun i ↦ ⟨f i.val.val, by rw [eq]; exact ⟨_,mem i,rfl⟩⟩
  have hg : Function.Injective g := by
    intro i j h
    exact Subtype.ext (Subtype.ext (inj (mem i) (mem j) (congrArg Subtype.val h)))
  exact hi.comp g hg

/-- For any prescribed selection of the maximum size, some blend
has rational values there and joint algebraic independence elsewhere. -/
theorem sharp_selection (H : OddZetaIndependence) (n : ℕ)
    (s : Finset ℕ) (hs : s.card = 2*n) :
    ∃ b : Blend n, Function.Injective b.t ∧
      (∀ k ∈ s, ∃ q : ℚ, b.moment (2*k+1) = (q : ℂ)) ∧
      AlgebraicIndependent ℚ (fun k : {k : ℕ // k ∉ s} ↦ b.moment (2*k.val+1)) := by
  obtain ⟨b,ht,hr⟩ := attainability n s hs
  refine ⟨b,ht,hr,saturation H b s hs ?_⟩
  intro k hk
  obtain ⟨q,hq⟩ := hr k hk
  rw [hq]
  exact isAlgebraic_ratCast ℚ (A := ℂ) q

end ThermalLight

#print axioms ThermalLight.parameter_count
#print axioms ThermalLight.Blend.count_of_selected
#print axioms ThermalLight.finite_odd_bound
#print axioms ThermalLight.independent_subset
#print axioms ThermalLight.two_source_fifth
#print axioms ThermalLight.exact_pair
#print axioms ThermalLight.sharp_pair
#print axioms ThermalLight.hidden_hot_source
#print axioms ThermalLight.Blend.range_lower_bound
#print axioms ThermalLight.Blend.fourth_moment
#print axioms ThermalLight.attainability
#print axioms ThermalLight.saturation
#print axioms ThermalLight.sharp_selection
#print axioms ThermalLight.infinite_support
#print axioms ThermalLight.spectrum_close
