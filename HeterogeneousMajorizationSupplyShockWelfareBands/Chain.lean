/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Compact
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Positive directed chains

A single geometric parameter determines every spending entry. The exponents
select one dominant entry in each active row and column, with a common
terminal entry. All additional entries are positive and of higher order.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}


/-- Place the focal buyer first, then use the decreasing ranks in the tuple with the zero sentinel. -/
def depth (σ : Fin n → ℝ) (i u : Fin n) : ℕ :=
  if u = i then 0 else ((order (otherRatios σ i)).symm u).val + 1

theorem depth_inj (σ : Fin n → ℝ) (i : Fin n) : Function.Injective (depth σ i) := by
  intro u v
  by_cases hu : u = i <;> by_cases hv : v = i <;>
    simp [depth,hu,hv,Fin.val_inj]

theorem depth_order {σ : Fin n → ℝ} (hσ : ∀ u, 0 < σ u ∧ σ u < 1) (i : Fin n)
    (j : Fin n) (hj : j.val+1 < n) :
    depth σ i (order (otherRatios σ i) j) = j.val+1 ∧
      descending (otherRatios σ i) j = ratio (σ (order (otherRatios σ i) j)) := by
  let v := otherRatios σ i
  have hne : order v j ≠ i := by
    intro he
    let k : Fin n := ⟨j.val+1,hj⟩
    have hk : order v k ≠ i := by
      rw [← he]
      exact (order v).injective.ne (fun e => Nat.succ_ne_self j.val (congrArg Fin.val e))
    have hh : v (order v k) ≤ v (order v j) := desc_anti v (show j ≤ k from Nat.le_succ _)
    rw [he] at hh
    have hl : 0 < v (order v k) := by
      change 0 < otherRatios σ i (order v k)
      rw [otherRatios,ite_eq_right hk]
      exact div_pos (sub_pos.mpr (hσ _).2) (hσ _).1
    exact (hl.trans_le hh).ne (by simp [v,otherRatios])
  change depth σ i (order v j) = _ ∧ otherRatios σ i (order v j) = _
  exact ⟨by simp only [depth,show otherRatios σ i = v from rfl,ite_eq_right hne,
    Equiv.symm_apply_apply], ite_eq_right hne⟩

/-- Order of vanishing for a row of depth r and a column of depth c. -/
def degree (k r c : ℕ) :=
  if r = c ∧ r < k then 2*(k-r) else
  if r = c+1 ∧ r < k then 2*(k-r)+1 else 2*k+2

theorem degree_row {k r c : ℕ} (h : r < k) (hne : c ≠ r) :
    degree k r r < degree k r c := by unfold degree; split_ifs <;> omega

theorem degree_col {k r c : ℕ} (h : c < k) (hne : r ≠ min (c+1) (k-1)) :
    degree k (min (c+1) (k-1)) c < degree k r c := by unfold degree; split_ifs <;> omega

/-- Spending matrix with common geometric scale (1/2)^v and goods ordered by e. -/
def chain (σ : Fin n → ℝ) (i : Fin n) (e : Equiv.Perm (Fin m)) (v : ℕ)
    (u : Fin n) (j : Fin m) :=
  ((1/2 : ℝ)^v) ^ degree (min n m) (depth σ i u) (e.symm j).val

theorem chain_pos (σ : Fin n → ℝ) (i : Fin n) (e : Equiv.Perm (Fin m)) (v u j) :
    0 < chain σ i e v u j := by unfold chain; positivity

theorem dominant_power {d : Fin m → ℕ} {j : Fin m}
    (hd : ∀ l, l ≠ j → d j < d l) :
    Dominant (fun v k => ((1/2 : ℝ)^v) ^ d k) j := by
  intro l
  by_cases he : l = j
  · subst l
    simp
  have h := hd l he
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).pow (d l-d j)
  rw [ite_eq_right he]
  rw [zero_pow (by omega : d l - d j ≠ 0)] at ht
  apply ht.congr'
  filter_upwards with v
  rw [pow_sub₀ _ (by positivity) h.le]
  exact (div_eq_mul_inv _ _).symm

variable {σ : Fin n → ℝ} {i : Fin n} {e : Equiv.Perm (Fin m)}
    {z X : Fin m → ℝ} {Y : Fin n → ℝ}

theorem Limiting.chain_row (h : Limiting (chain σ i e) σ z X Y) (j : Fin m) (u : Fin n)
    (hj : j.val < min n m) (hu : depth σ i u = j.val) : Y u = X (e j) := by
  apply h.row
  apply dominant_power (d := fun l => degree (min n m) (depth σ i u) (e.symm l).val)
  intro l hl
  rw [Equiv.symm_apply_apply,hu]
  exact degree_row hj (fun hh => hl (e.symm_apply_eq.mp (Fin.ext hh)))

theorem Limiting.chain_col (h : Limiting (chain σ i e) σ z X Y) (j : Fin m) (u : Fin n)
    (hj : j.val < min n m) (hu : depth σ i u = min (j.val+1) (min n m-1)) :
    σ u*X (e j) + (1-σ u)*Y u = z (e j) := by
  apply h.col
  apply dominant_power (d := fun v => degree (min n m) (depth σ i v) (e.symm (e j)).val)
  intro v hv
  rw [Equiv.symm_apply_apply,hu]
  exact degree_col hj (fun hh => hv (depth_inj σ i (hh.trans hu.symm)))

end
end CESFisher
