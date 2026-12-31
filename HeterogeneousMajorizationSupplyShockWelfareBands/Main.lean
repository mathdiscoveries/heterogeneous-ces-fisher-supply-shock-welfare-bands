/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Uniform
public import HeterogeneousMajorizationSupplyShockWelfareBands.Sequence
public import HeterogeneousMajorizationSupplyShockWelfareBands.Scaling

/-!
# Heterogeneous complementary CES welfare theorem

This combines strict row majorization and independence of the focal elasticity
with sharp nonuniform shock bands and size stability for intervals and sequences.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}



/-- Strict majorization independent of own elasticity, the sharp band for each
nonconstant positive shock, and the size-uniform interval and sequence criteria.
The infinite product of ratios greater than one is bounded precisely when its
finite subproducts are uniformly bounded. The tail condition expresses limsup below one. -/
theorem ces_fisher_heterogeneous_complementary_welfare_majorization_band_stability
    (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (σ : Fin n → ℝ) (hσ : ∀ u, 0 < σ u ∧ σ u < 1) :
    (∀ (B : Fin n → ℝ) (s : Fin m → ℝ) (a : Fin n → Fin m → ℝ) (i : Fin n),
      (∀ u, 0 < B u) → (∀ j, 0 < s j) → (∀ u j, 0 < a u j) →
      StrictHLPMajorized (welfareElasticityRow B s a σ i) (cascadeVector n m σ i)) ∧
    (∀ (i : Fin n) (τ : Fin n → ℝ), (∀ u, u ≠ i → τ u = σ u) →
      cascadeVector n m τ i = cascadeVector n m σ i) ∧
    (∀ (g : Fin m → ℝ) (i : Fin n), NonUniformPos g →
      StrictBand (ratios σ i {g})
        (∏ t, g (Tuple.sort g t) ^ cascadeVector n m σ i t)
        (∏ t, descending g t ^ cascadeVector n m σ i t)) ∧
    (∀ lo hi : ℝ, 0 < lo → lo ≤ hi → hi < 1 →
      let profiles := fun d : ℕ => {τ : Fin d → ℝ | ∀ u, lo ≤ τ u ∧ τ u ≤ hi}
      (∀ (q : ℕ) (g : ℝ), 1 ≤ q → 1 < g →
        (Stable (outcomes profiles (fixedShock q g)) ↔ 1 / 2 ≤ lo)) ∧
      (∀ g : ℝ, 1 < g →
        (Stable (outcomes profiles (subsetShock g)) ↔ 1 / 2 < lo)) ∧
      (∀ a b : ℝ, 0 < a → a < b →
        (Stable (outcomes profiles (boxShock a b)) ↔ 1 / 2 < lo))) ∧
    (∀ τ : ℕ → ℝ, (∀ u, 0 < τ u ∧ τ u < 1) →
      let profiles := fun d : ℕ => {fun u : Fin d => τ u.val}
      let productsBounded := ∃ K : ℝ, ∀ d : ℕ, 2 ≤ d → ∀ t : ℕ, 1 ≤ t → t < d →
        prefixProduct τ d t ≤ K
      let sumsBounded := ∃ K : ℝ, ∀ d : ℕ, 2 ≤ d →
        (∑ t ∈ Finset.range (d - 1), prefixProduct τ d (t + 1)) ≤ K
      (∀ (q : ℕ) (g : ℝ), 1 ≤ q → 1 < g →
        (Stable (outcomes profiles (fixedShock q g)) ↔ productsBounded)) ∧
      (productsBounded ↔
        (∃ R : ℝ, ∀ u, ratio (τ u) ≤ R) ∧
        (∃ K : ℝ, ∀ F : Finset ℕ, (∀ u ∈ F, τ u < 1 / 2) →
          (∏ u ∈ F, ratio (τ u)) ≤ K)) ∧
      (∀ g : ℝ, 1 < g →
        (Stable (outcomes profiles (subsetShock g)) ↔ sumsBounded)) ∧
      (∀ a b : ℝ, 0 < a → a < b →
        (Stable (outcomes profiles (boxShock a b)) ↔ sumsBounded)) ∧
      ((∃ θ : ℝ, θ < 1 ∧ ∀ᶠ u in atTop, ratio (τ u) ≤ θ) → sumsBounded)) := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun _ _ _ i hB hs ha => majorization hσ ⟨hB,hs,ha⟩ i,
    fun i τ h => own_independent σ τ i h,fun _ i hg => shock_band hσ hm i hg,?_,?_⟩
  · intro lo hi hlo hle hhi
    have hp := interval_valid hlo hhi
    have he := interval_products hlo hle hhi
    have hs := interval_sums hlo hle hhi
    exact ⟨fun _ _ hq hg => (fixed_stable hp hq hg).trans he,
      fun _ hg => (subset_stable hp hg).trans hs,
      fun _ _ ha hab => (box_stable hp ha hab).trans hs⟩
  intro τ hτ
  have hp := prefix_valid hτ
  exact ⟨fun _ _ hq hg => (fixed_stable hp hq hg).trans prefix_products,
    prefix_products.symm.trans (finite_criterion hτ),
    fun _ hg => (subset_stable hp hg).trans prefix_sums,
    fun _ _ ha hab => (box_stable hp ha hab).trans prefix_sums,
    fun ht => prefix_sums.mp (tail_sums hτ ht)⟩

end
end CESFisher
