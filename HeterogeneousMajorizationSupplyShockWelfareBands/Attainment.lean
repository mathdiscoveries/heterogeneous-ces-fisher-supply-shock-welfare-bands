/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Sharp
public import HeterogeneousMajorizationSupplyShockWelfareBands.Variation

/-!
# Limits of positive markets

The same construction gives the supremum of the row norm and both
endpoints for a fixed shock. Order bounds pass to the limit.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}


theorem band_of_limits {R : Set ℝ} {a b : ℝ}
    (hs : ∀ x ∈ R, a < x ∧ x < b)
    (hl : ∃ f : ℕ → ℝ, (∀ v, f v ∈ R) ∧ Tendsto f atTop (𝓝 a))
    (hu : ∃ f : ℕ → ℝ, (∀ v, f v ∈ R) ∧ Tendsto f atTop (𝓝 b)) :
    StrictBand R a b := by
  obtain ⟨f,hf,ht⟩ := hl
  obtain ⟨g,hg,ht'⟩ := hu
  exact ⟨hs,⟨fun x hx => (hs x hx).1.le,fun _ h =>
    ge_of_tendsto ht (Eventually.of_forall fun v => h (hf v))⟩,
    fun x hx => (hs x hx).2.le,fun _ h =>
    le_of_tendsto ht' (Eventually.of_forall fun v => h (hg v))⟩

theorem ratio_limit [Nonempty (Fin n)] [Nonempty (Fin m)]
    {σ : Fin n → ℝ} (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hm : 2 ≤ m) (i : Fin n)
    {G : Set (Fin m → ℝ)} {g : Fin m → ℝ} (hg : ∀ j, 0 < g j) (hG : g ∈ G)
    (p : Equiv.Perm (Fin m)) :
    ∃ f : ℕ → ℝ, (∀ v, f v ∈ ratios σ i G) ∧
      Tendsto f atTop (𝓝 (∏ j, g (p j) ^ cascadeVector n m σ i j)) := by
  obtain ⟨B,s,a,hM,_,ht⟩ := realize_order hσ hm i hg p
  exact ⟨_,fun v => ⟨B v,s v,a v,g,hM v,hG,rfl⟩,ht⟩

theorem shock_band [Nonempty (Fin n)] [Nonempty (Fin m)]
    {σ : Fin n → ℝ} (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hm : 2 ≤ m) (i : Fin n)
    {g : Fin m → ℝ} (hg : NonUniformPos g) :
    StrictBand (ratios σ i {g})
      (∏ t, g (Tuple.sort g t) ^ cascadeVector n m σ i t)
      (∏ t, descending g t ^ cascadeVector n m σ i t) := by
  refine band_of_limits ?_ (ratio_limit (G := {g}) hσ hm i hg.1 rfl (Tuple.sort g))
    (ratio_limit (G := {g}) hσ hm i hg.1 rfl (order g))
  rintro _ ⟨B,s,a,g',hM,hg',rfl⟩
  obtain rfl : g' = g := hg'
  exact strict_shock hσ hM i hg

theorem abs_desc (v : Fin m → ℝ) : ∑ j, |descending v j| = ∑ j, |v j| :=
  Equiv.sum_comp (order v) (fun j => |v j|)

/-- The norm is strictly below its exact supremum. All sorted coordinates approach
the same cascade along one sequence of positive markets for the specified buyer. -/
theorem row_norm_and_attainment (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (σ : Fin n → ℝ) (hσ : ∀ u, 0 < σ u ∧ σ u < 1) (i : Fin n) :
    (∀ B s a, PositiveMarket B s a →
      (∑ j : Fin m, |welfareElasticityRow B s a σ i j|) < 1 + 2 * cascadeSum m σ i) ∧
    IsLUB {x : ℝ | ∃ B s a, PositiveMarket B s a ∧
      x = ∑ j : Fin m, |welfareElasticityRow B s a σ i j|} (1 + 2 * cascadeSum m σ i) ∧
    ∃ (B : ℕ → Fin n → ℝ) (s : ℕ → Fin m → ℝ) (a : ℕ → Fin n → Fin m → ℝ),
      (∀ v, PositiveMarket (B v) (s v) (a v)) ∧
      Tendsto (fun v => descending (welfareElasticityRow (B v) (s v) (a v) σ i))
        atTop (𝓝 (cascadeVector n m σ i)) := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hh : ∀ B s a, PositiveMarket B s a →
      (∑ j, |welfareElasticityRow B s a σ i j|) < 1 + 2 * cascadeSum m σ i :=
    fun _ _ _ h => row_variation hσ hn hm i h
  obtain ⟨B,s,a,hM,ht,_⟩ := realize_order hσ hm i (g := fun _ => 1)
    (fun _ => zero_lt_one) (Equiv.refl _)
  refine ⟨hh,⟨?_,?_⟩,B,s,a,hM,ht⟩
  · rintro _ ⟨b,t,w,h,rfl⟩
    exact (hh b t w h).le
  intro U hU
  have h := tendsto_finsetSum univ (fun j _ => (tendsto_pi_nhds.mp ht j).abs)
  rw [cascade_variation hσ (by omega : 0 < m)] at h
  apply le_of_tendsto h
  filter_upwards with v
  rw [abs_desc]
  exact hU ⟨B v,s v,a v,hM v,rfl⟩

end
end CESFisher
