/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Interval

/-!
# Sequences of elasticities

A leading product is the maximum over subsets of the given size. Passing
to larger prefixes accommodates every finite subset of natural indices.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}


/-- Profiles obtained by truncation without reordering the original buyers. -/
def prefixes (τ : ℕ → ℝ) (d : ℕ) : Set (Fin d → ℝ) := {fun u => τ u.val}

variable {τ : ℕ → ℝ}

theorem prefix_valid (h : ∀ u, 0 < τ u ∧ τ u < 1) : Valid (prefixes τ) := by
  rintro d _ rfl u
  exact h u.val

theorem prefix_products :
    Products (prefixes τ) ↔ ∃ K : ℝ, ∀ d : ℕ, 2 ≤ d → ∀ t : ℕ, 1 ≤ t → t < d →
      prefixProduct τ d t ≤ K := by
  constructor
  · rintro ⟨K,h⟩
    exact ⟨K,fun d hd => h d hd _ rfl⟩
  rintro ⟨K,h⟩
  refine ⟨K,?_⟩
  rintro d hd _ rfl
  exact h d hd

theorem prefix_sums :
    Sums (prefixes τ) ↔ ∃ K : ℝ, ∀ d : ℕ, 2 ≤ d →
      (∑ t ∈ range (d-1), prefixProduct τ d (t+1)) ≤ K := by
  constructor
  · rintro ⟨K,h⟩
    exact ⟨K,fun d hd => h d hd _ rfl⟩
  rintro ⟨K,h⟩
  refine ⟨K,?_⟩
  rintro d hd _ rfl
  exact h d hd

theorem finite_products (h : ∀ u, 0 < τ u ∧ τ u < 1)
    (hp : Products (prefixes τ)) :
    ∃ K : ℝ, ∀ F : Finset ℕ, (∏ u ∈ F, ratio (τ u)) ≤ K := by
  obtain ⟨K,hK⟩ := prefix_products.mp hp
  refine ⟨max 1 K,fun F => ?_⟩
  by_cases h0 : F = ∅
  · simp [h0]
  obtain ⟨N,hN⟩ := F.exists_nat_subset_range
  let d := N+2
  let A := univ.filter fun u : Fin d => u.val ∈ F
  have he : A.image Fin.val = F := by
    ext u
    constructor
    · rintro hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      exact (mem_filter.mp hj).2
    intro hu
    have hl := mem_range.mp (hN hu)
    exact mem_image.mpr ⟨⟨u,by unfold d; omega⟩,mem_filter.mpr ⟨mem_univ _,hu⟩,rfl⟩
  have hc : A.card = F.card := (card_image_of_injective _ Fin.val_injective).symm.trans
    (congrArg Finset.card he)
  have hl : A.card < d := by
    have := card_le_card hN
    rw [card_range] at this
    unfold d; omega
  have hh : 1 ≤ A.card := hc.symm ▸ (card_pos.mpr (nonempty_iff_ne_empty.mpr h0))
  rw [← he,prod_image Fin.val_injective.injOn]
  exact (top_prod (v := fun j : Fin d => ratio (τ j.val))
    (fun j => (ratio_pos (h j.val)).le) A rfl hl).trans
    ((hK d (by unfold d; omega) A.card hh hl).trans (le_max_right _ _))

theorem finite_criterion (h : ∀ u, 0 < τ u ∧ τ u < 1) :
    Products (prefixes τ) ↔
      (∃ R : ℝ, ∀ u, ratio (τ u) ≤ R) ∧
      (∃ K : ℝ, ∀ F : Finset ℕ, (∀ u ∈ F, τ u < 1/2) →
        (∏ u ∈ F, ratio (τ u)) ≤ K) := by
  constructor
  · intro hp
    obtain ⟨K,hK⟩ := finite_products h hp
    exact ⟨⟨K,fun u => by simpa using hK {u}⟩,⟨K,fun F _ => hK F⟩⟩
  rintro ⟨_,K,hK⟩
  apply prefix_products.mpr
  refine ⟨K,fun d _ t _ _ => ?_⟩
  let v := fun j : Fin d => ratio (τ j.val)
  let F := (leaders v t).image Fin.val
  have he : prefixProduct τ d t = ∏ u ∈ F, ratio (τ u) := by
    rw [prefixProduct,← leader_prod,prod_image Fin.val_injective.injOn]
  rw [he]
  refine le_trans (prod_le_prod_of_subset_of_le_one₀
    (filter_subset (fun u => τ u < 1/2) F) (fun u _ => (ratio_pos (h u)).le) ?_)
    (hK _ fun _ hu => (mem_filter.mp hu).2)
  intro u hu hn
  have hl : ¬ τ u < 1/2 := fun hh => hn (mem_filter.mpr ⟨hu,hh⟩)
  exact (div_le_one (h u).1).mpr (by linarith)

theorem tail_sums (h : ∀ u, 0 < τ u ∧ τ u < 1)
    (ht : ∃ θ : ℝ, θ < 1 ∧ ∀ᶠ u in atTop, ratio (τ u) ≤ θ) : Sums (prefixes τ) := by
  obtain ⟨θ,hl,hθ⟩ := ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 hθ
  have hp := (ratio_pos (h N)).trans_le (hN N le_rfl)
  let f := fun u => max 1 (ratio (τ u) / θ)
  let C := ∏ u ∈ range N, f u
  have hf (u) : 1 ≤ f u := le_max_left _ _
  have hc : 0 ≤ C := prod_nonneg fun u _ => zero_le_one.trans (hf u)
  apply prefix_sums.mpr
  refine ⟨C * (1 / (1-θ)),fun d _ => ?_⟩
  refine le_trans (sum_le_sum ?_) (geometric_bound hp.le hl hc (d-1))
  intro t ht
  let v (j : Fin d) := ratio (τ j.val)
  let A := leaders v (t+1)
  have ha : A.card = t+1 := card_leaders _ (by have := mem_range.mp ht; omega)
  have he : (∏ j ∈ A, v j / θ) ≤ C := by
    refine le_trans (prod_le_prod_of_subset_of_le_one₀
      (filter_subset (fun j => j.val < N) A)
      (fun j _ => (div_pos (ratio_pos (h j.val)) hp).le)
      (fun j hj hn => (div_le_one hp).mpr (hN _ (le_of_not_gt fun hh =>
        hn (mem_filter.mpr ⟨hj,hh⟩))))) ?_
    apply prod_le_prod_of_injOn₀ (t := range N) (g := f) Fin.val Fin.val_injective.injOn
    · intro u hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      exact mem_range.mpr (mem_filter.mp hj).2
    · exact fun j _ => le_max_right _ _
    · exact fun j _ => (div_pos (ratio_pos (h j.val)) hp).le
    · exact fun u _ _ => hf u
  rw [prod_div_distrib,prod_const,ha] at he
  change topProduct v (t+1) ≤ _
  rw [← leader_prod]
  exact (div_le_iff₀ (pow_pos hp _)).mp he


end
end CESFisher
