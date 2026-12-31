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

end

end CESFisher
