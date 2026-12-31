/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Complementary CES markets and supply shocks

Buyers and goods use zero-based finite indices. Demand is given by the CES formula.
The market assertions connect that formula to utility maximization and guarantee
that the chosen price and the log derivatives are well defined on the positive domain.
-/

@[expose] public section

namespace CESFisher

open Filter Topology
open scoped Classical ContDiff

noncomputable section

variable {n m : ℕ}

/-- Strict positivity of budgets, supplies and the full array of utility weights. -/
def PositiveMarket (B : Fin n → ℝ) (s : Fin m → ℝ) (a : Fin n → Fin m → ℝ) : Prop :=
  (∀ u, 0 < B u) ∧ (∀ j, 0 < s j) ∧ ∀ u j, 0 < a u j

/-- CES utility with exponent 1 − 1/σ, extended by zero on the boundary. -/
def utility (σ : ℝ) (a x : Fin m → ℝ) : ℝ :=
  if ∀ j, 0 < x j then
    (∑ j, a j * x j ^ (1 - 1 / σ)) ^ (1 / (1 - 1 / σ))
  else 0

/-- Quantity of each good obtained by dividing CES expenditure by price. -/
def demand (B σ : ℝ) (a p : Fin m → ℝ) (j : Fin m) : ℝ :=
  B * (a j ^ σ * p j ^ (1 - σ) / (∑ l, a l ^ σ * p l ^ (1 - σ))) / p j

/-- Positive prices at which aggregate demand equals each supply. -/
def Clears (B : Fin n → ℝ) (s : Fin m → ℝ) (a : Fin n → Fin m → ℝ)
    (σ : Fin n → ℝ) (p : Fin m → ℝ) : Prop :=
  (∀ j, 0 < p j) ∧ ∀ j, ∑ u, demand (B u) (σ u) (a u) p j = s j

/-- Select the clearing prices whenever they exist. -/
def price (B : Fin n → ℝ) (s : Fin m → ℝ) (a : Fin n → Fin m → ℝ)
    (σ : Fin n → ℝ) : Fin m → ℝ :=
  Classical.epsilon (Clears B s a σ)

/-- Equilibrium indirect utility of the indicated buyer. -/
def welfare (B : Fin n → ℝ) (s : Fin m → ℝ) (a : Fin n → Fin m → ℝ)
    (σ : Fin n → ℝ) (i : Fin n) : ℝ :=
  utility (σ i) (a i) (demand (B i) (σ i) (a i) (price B s a σ))

/-- Log welfare derivative along a log supply change in good j alone. -/
def welfareElasticityRow (B : Fin n → ℝ) (s : Fin m → ℝ) (a : Fin n → Fin m → ℝ)
    (σ : Fin n → ℝ) (i : Fin n) (j : Fin m) : ℝ :=
  deriv (fun t : ℝ =>
    Real.log (welfare B (fun l => if l = j then s l * Real.exp t else s l) a σ i)) 0

/-- Ratio after multiplying supplies coordinatewise, with budgets and tastes fixed. -/
def shockRatio (B : Fin n → ℝ) (s : Fin m → ℝ) (a : Fin n → Fin m → ℝ)
    (σ : Fin n → ℝ) (i : Fin n) (g : Fin m → ℝ) : ℝ :=
  welfare B (g * s) a σ i / welfare B s a σ i

/-- Decreasing order statistics, retaining multiplicities. -/
def descending (v : Fin n → ℝ) (j : Fin n) : ℝ :=
  v (Tuple.sort v j.rev)

/-- Complementary elasticity ratio. -/
def ratio (σ : ℝ) : ℝ := (1 - σ) / σ

/-- Replace the focal buyer by a zero sentinel, below every other positive ratio. -/
def otherRatios (σ : Fin n → ℝ) (i u : Fin n) : ℝ :=
  if u = i then 0 else ratio (σ u)

/-- Product of the largest t entries for t at most the length, including the empty product. -/
def topProduct (v : Fin n → ℝ) (t : ℕ) : ℝ :=
  ∏ j : Fin n with j.val < t, descending v j

/-- Decreasing rearrangement of the signed cascade, padded with zeros.
For d before the last level the magnitude is P(d) + P(d+1), and at the last it is P(d). -/
def cascadeVector (n m : ℕ) (σ : Fin n → ℝ) (i : Fin n) : Fin m → ℝ :=
  let k := min n m
  let P := topProduct (otherRatios σ i)
  descending (fun d : Fin m =>
    if d.val < k then
      (-1 : ℝ) ^ d.val * (P d.val + if d.val + 1 < k then P (d.val + 1) else 0)
    else 0)

/-- Sum L of the nonempty leading products up to length min(n,m) − 1. -/
def cascadeSum (m : ℕ) (σ : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ d ∈ Finset.range (min n m - 1), topProduct (otherRatios σ i) (d + 1)

/-- Unit sums and strict upper partial-sum inequalities at every proper positive length. -/
def StrictHLPMajorized (x w : Fin m → ℝ) : Prop :=
  (∑ j, x j) = 1 ∧ (∑ j, w j) = 1 ∧
    ∀ q : ℕ, 1 ≤ q → q < m →
      (∑ j : Fin m with j.val < q, descending x j) <
      ∑ j : Fin m with j.val < q, descending w j

/-- Positive multipliers with at least two distinct levels. -/
def NonUniformPos (g : Fin m → ℝ) : Prop :=
  (∀ j, 0 < g j) ∧ ∃ j l, g j < g l

/-- Ratios realized for a fixed profile and buyer over positive markets and allowed shocks. -/
def ratios (σ : Fin n → ℝ) (i : Fin n) (G : Set (Fin m → ℝ)) : Set ℝ :=
  {x | ∃ B s a g, PositiveMarket B s a ∧ g ∈ G ∧ x = shockRatio B s a σ i g}

/-- A strict two-sided bound with the stated greatest lower and least upper bounds. -/
def StrictBand (R : Set ℝ) (lo hi : ℝ) : Prop :=
  (∀ x ∈ R, lo < x ∧ x < hi) ∧ IsGLB R lo ∧ IsLUB R hi

/-- Multiply exactly a chosen q-element proper subset by g. -/
def fixedShock (q : ℕ) (g : ℝ) (m : ℕ) : Set (Fin m → ℝ) :=
  {h | q < m ∧ ∃ S : Finset (Fin m), S.card = q ∧ h = fun j => if j ∈ S then g else 1}

/-- Allow every nonempty proper subset of goods. -/
def subsetShock (g : ℝ) (m : ℕ) : Set (Fin m → ℝ) :=
  {h | ∃ q, 1 ≤ q ∧ h ∈ fixedShock q g m}

/-- All multiplier vectors in a closed box, including constant vectors. -/
def boxShock (lo hi : ℝ) (m : ℕ) : Set (Fin m → ℝ) :=
  {h | ∀ j, lo ≤ h j ∧ h j ≤ hi}

/-- Range over all sizes at least two, all allowed profiles, buyers, markets and shocks. -/
def outcomes (profiles : (n : ℕ) → Set (Fin n → ℝ))
    (shocks : (m : ℕ) → Set (Fin m → ℝ)) : Set ℝ :=
  {x | ∃ (n m : ℕ) (σ : Fin n → ℝ) (i : Fin n),
    2 ≤ n ∧ 2 ≤ m ∧ σ ∈ profiles n ∧ x ∈ ratios σ i (shocks m)}

/-- One positive lower bound and one finite upper bound for the entire range. -/
def Stable (R : Set ℝ) : Prop :=
  ∃ L U : ℝ, 0 < L ∧ L ≤ U ∧ ∀ x ∈ R, L ≤ x ∧ x ≤ U

/-- Leading product after sorting the ratios of the first n buyers of a sequence. -/
def prefixProduct (σ : ℕ → ℝ) (n t : ℕ) : ℝ :=
  topProduct (fun u : Fin n => ratio (σ u.val)) t

/-! ## Equilibrium and the welfare theorems -/

/-- The CES demand is positive and uniquely maximizes utility on the nonnegative
budget set. The selected clearing price is unique and smooth in supply.
Equilibrium utility is positive and the defining log derivatives exist. -/
theorem market_foundations (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (σ : Fin n → ℝ) (hσ : ∀ u, 0 < σ u ∧ σ u < 1)
    (B : Fin n → ℝ) (s : Fin m → ℝ) (a : Fin n → Fin m → ℝ)
    (hmarket : PositiveMarket B s a) :
    (∀ (p : Fin m → ℝ), (∀ j, 0 < p j) → ∀ i : Fin n,
      let x := demand (B i) (σ i) (a i) p
      (∀ j, 0 < x j) ∧ (∑ j, p j * x j) = B i ∧
      ∀ y : Fin m → ℝ, (∀ j, 0 ≤ y j) → (∑ j, p j * y j) ≤ B i →
        y ≠ x → utility (σ i) (a i) y < utility (σ i) (a i) x) ∧
    Clears B s a σ (price B s a σ) ∧
    (∀ p, Clears B s a σ p → p = price B s a σ) ∧
    ContDiffAt ℝ ∞ (fun z => price B z a σ) s ∧
    ∀ i, 0 < welfare B s a σ i ∧ ∀ j,
      HasDerivAt (fun t : ℝ =>
        Real.log (welfare B (fun l => if l = j then s l * Real.exp t else s l) a σ i))
        (welfareElasticityRow B s a σ i j) 0 := by
  sorry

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
  sorry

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
  sorry

/-- Under uniform scaling the ratio and both ordered products equal the common multiplier. -/
theorem uniform_scaling (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (σ : Fin n → ℝ) (hσ : ∀ u, 0 < σ u ∧ σ u < 1) (i : Fin n)
    (B : Fin n → ℝ) (s : Fin m → ℝ) (a : Fin n → Fin m → ℝ)
    (hmarket : PositiveMarket B s a) (c : ℝ) (hc : 0 < c) :
    let g : Fin m → ℝ := fun _ => c
    shockRatio B s a σ i g = c ∧
    (∏ t, g (Tuple.sort g t) ^ cascadeVector n m σ i t) = c ∧
    (∏ t, descending g t ^ cascadeVector n m σ i t) = c := by
  sorry

/-- For each endpoint separately the same market sequence approaches the endpoint
and realizes the limiting sorted elasticity row at the unshocked supplies. -/
theorem joint_sharpness (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (σ : Fin n → ℝ) (hσ : ∀ u, 0 < σ u ∧ σ u < 1) (i : Fin n)
    (g : Fin m → ℝ) (hg : ∀ j, 0 < g j) :
    ∀ z : ℝ, z = (∏ t, g (Tuple.sort g t) ^ cascadeVector n m σ i t) ∨
      z = (∏ t, descending g t ^ cascadeVector n m σ i t) →
    ∃ (B : ℕ → Fin n → ℝ) (s : ℕ → Fin m → ℝ) (a : ℕ → Fin n → Fin m → ℝ),
      (∀ v, PositiveMarket (B v) (s v) (a v)) ∧
      Tendsto (fun v => descending (welfareElasticityRow (B v) (s v) (a v) σ i))
        atTop (𝓝 (cascadeVector n m σ i)) ∧
      Tendsto (fun v => shockRatio (B v) (s v) (a v) σ i g) atTop (𝓝 z) := by
  sorry

/-- Corollary 7 of the paper gives exact strict bands for a fixed subset size, all nonempty
proper subsets, and all multipliers in a fixed positive box. -/
theorem shock_family_bands (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (σ : Fin n → ℝ) (hσ : ∀ u, 0 < σ u ∧ σ u < 1) (i : Fin n) :
    (∀ (q : ℕ) (g : ℝ), 1 ≤ q → q < m → 1 < g →
      StrictBand (ratios σ i (fixedShock q g m))
        (g ^ (∑ j : Fin m with m - q ≤ j.val, cascadeVector n m σ i j))
        (g ^ (∑ j : Fin m with j.val < q, cascadeVector n m σ i j))) ∧
    (∀ g : ℝ, 1 < g →
      StrictBand (ratios σ i (subsetShock g m))
        (g ^ (-cascadeSum m σ i)) (g ^ (1 + cascadeSum m σ i))) ∧
    (∀ a b : ℝ, 0 < a → a < b →
      StrictBand (ratios σ i (boxShock a b m))
        (a * (b / a) ^ (-cascadeSum m σ i)) (b * (b / a) ^ cascadeSum m σ i)) := by
  sorry

end

end CESFisher
