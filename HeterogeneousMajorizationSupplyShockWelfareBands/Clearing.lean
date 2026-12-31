/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import HeterogeneousMajorizationSupplyShockWelfareBands.Response

/-!
# Existence of clearing prices

Minimize the price objective on a positive box. A budget bound controls the
upper faces, and demand from one buyer controls the lower faces.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)]

variable {B σ : Fin n → ℝ} {a : Fin n → Fin m → ℝ} {s p : Fin m → ℝ}

/-- Price objective used for the coordinate derivative tests in the compact box. -/
def dual (B σ : Fin n → ℝ) (a : Fin n → Fin m → ℝ) (s p : Fin m → ℝ) :=
  bill s p - ∑ i, B i / (1 - σ i) * log (den (σ i) (a i) p)

omit [Nonempty (Fin n)] [Nonempty (Fin m)] in
theorem den_smooth {w : Fin m → ℝ} (r : ℝ) (hp : ∀ j, 0 < p j) :
    ContDiffAt ℝ ∞ (den r w) p := by
  apply ContDiffAt.sum
  intro l _
  exact contDiffAt_const.mul
    ((contDiffAt_apply ℝ (fun _ : Fin m => ℝ) l p).rpow_const_of_ne (hp l).ne')

omit [Nonempty (Fin n)] in
theorem dual_cont (B σ : Fin n → ℝ) (ha : ∀ i j, 0 < a i j) (s : Fin m → ℝ)
    (hp : ∀ j, 0 < p j) : ContinuousAt (dual B σ a s) p := by
  unfold dual bill
  apply ContinuousAt.sub
  · apply tendsto_finsetSum
    intro j _
    exact continuousAt_const.mul (continuous_apply j).continuousAt
  apply tendsto_finsetSum
  intro i _
  exact continuousAt_const.mul ((den_smooth (w := a i) (σ i) hp).continuousAt.log
    (den_pos (σ i) (ha i) hp).ne')

omit [Nonempty (Fin n)] in
theorem dual_deriv (hb : ∀ i, 0 < B i) (hσ : ∀ i, 0 < σ i ∧ σ i < 1)
    (ha : ∀ i j, 0 < a i j) (s : Fin m → ℝ) (hp : ∀ j, 0 < p j) (k : Fin m) :
    HasDerivAt (fun t : ℝ => dual B σ a s (p + t • (fun j => if j = k then (1 : ℝ) else 0)))
      (s k - aggregate B σ a p k) 0 := by
  let v := fun j => if j = k then (1 : ℝ) else 0
  have hP := line_deriv p v 0
  have h₀ : ∀ j, 0 < (p + (0 : ℝ) • v) j := by simpa using hp
  apply HasDerivAt.sub
  · have h : HasDerivAt (fun t : ℝ => bill s (p + t • v)) (bill s v) 0 :=
      HasDerivAt.fun_sum fun j _ => (hasDerivAt_pi.mp hP j).const_mul (s j)
    simpa [bill, v] using h
  apply HasDerivAt.fun_sum
  intro i _
  have hd := den_pos (σ i) (ha i) h₀
  have h := ((den_deriv (hb i) (ha i) h₀ hP (σ i)).log hd.ne').const_mul (B i / (1 - σ i))
  convert h using 1
  simp only [zero_smul, add_zero]
  have e : ∀ x, bill x v = x k := by simp [bill, v]
  rw [e]
  have := den_pos (σ i) (ha i) hp
  have := sub_pos.mpr (hσ i).2
  have := hb i
  field_simp

omit [Nonempty (Fin n)] [Nonempty (Fin m)] in
theorem box_sign {L U : Fin m → ℝ} {f : (Fin m → ℝ) → ℝ} {d : ℝ} {k : Fin m}
    (hp : p ∈ Set.Icc L U) (hmin : IsMinOn f (Set.Icc L U) p)
    (hd : HasDerivAt (fun t : ℝ => f (p + t • (fun j => if j = k then (1 : ℝ) else 0))) d 0) :
    (p k < U k → 0 ≤ d) ∧ (L k < p k → d ≤ 0) := by
  let v := fun j => if j = k then (1 : ℝ) else 0
  have h (t : ℝ) (h₁ : L k ≤ p k + t) (h₂ : p k + t ≤ U k) :
      0 ≤ f (p + t • v) - f p := by
    apply sub_nonneg.mpr
    apply hmin
    constructor <;> intro j <;> by_cases e : j = k
    · simpa [v, e] using h₁
    · simpa [v, e] using hp.1 j
    · simpa [v, e] using h₂
    · simpa [v, e] using hp.2 j
  constructor
  · intro hu
    apply ge_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (sub_pos.mpr hu))] with t ht ht'
    change 0 < t at ht
    change t < U k - p k at ht'
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    exact mul_nonneg (inv_pos.mpr ht).le (h t (by linarith [hp.1 k]) (by linarith))
  · intro hl
    apply le_of_tendsto hd.tendsto_slope_zero_left
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (sub_neg.mpr hl))] with t ht ht'
    change t < 0 at ht
    change L k - p k < t at ht'
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht.le)
      (h t (by linarith) (by linarith [hp.2 k]))

theorem clears_exists (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hM : PositiveMarket B s a) :
    ∃ p, Clears B s a σ p := by
  obtain ⟨hb, hs, ha⟩ := hM
  let U := fun j => (∑ u, B u) / s j
  have hu (j) : 0 < U j := div_pos (sum_pos (fun u _ => hb u) univ_nonempty) (hs j)
  let i := Classical.arbitrary (Fin n)
  let A := fun j => B i * (a i j) ^ σ i / den (σ i) (a i) U / s j
  have hA (j) : 0 < A j := div_pos (div_pos (mul_pos (hb i)
    (rpow_pos_of_pos (ha i j) _)) (den_pos (σ i) (ha i) hu)) (hs j)
  let L := fun j => min (U j) (A j ^ (1 / σ i))
  have hl (j) : 0 < L j := lt_min (hu j) (rpow_pos_of_pos (hA j) _)
  have hlu : L ≤ U := fun j => min_le_left _ _
  obtain ⟨p, hp, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hlu)
    (show ContinuousOn (dual B σ a s) (Set.Icc L U) from fun p hp =>
      (dual_cont B σ ha s fun j => (hl j).trans_le (hp.1 j)).continuousWithinAt)
  have hpos (j) : 0 < p j := (hl j).trans_le (hp.1 j)
  refine ⟨p, hpos, fun j => ?_⟩
  change aggregate B σ a p j = s j
  have h := box_sign hp hmin (dual_deriv hb hσ ha s hpos j)
  apply le_antisymm
  · rcases (hp.2 j).lt_or_eq with hlt | he
    · exact sub_nonneg.mp (h.1 hlt)
    apply le_of_mul_le_mul_left _ (hpos j)
    have hj : p j * s j = ∑ u, B u := he ▸ div_mul_cancel₀ _ (hs j).ne'
    rw [hj, aggregate, mul_sum]
    apply sum_le_sum
    intro u _
    conv_rhs => rw [← budget_eq (B u) (σ u) (ha u) hpos]
    exact single_le_sum (f := fun k => p k * demand (B u) (σ u) (a u) p k)
      (fun k _ => (mul_pos (hpos k) (demand_pos _ (hb u) (ha u) hpos k)).le) (mem_univ j)
  · rcases (hp.1 j).lt_or_eq with hlt | he
    · exact sub_nonpos.mp (h.2 hlt)
    have hden : den (σ i) (a i) p ≤ den (σ i) (a i) U := by
      apply sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow (hpos k).le (hp.2 k) (sub_nonneg.mpr (hσ i).2.le))
        (rpow_pos_of_pos (ha i k) _).le
    have hj : p j ^ σ i ≤ A j := by
      have hle : p j ≤ A j ^ (1 / σ i) := he ▸ min_le_right _ _
      have hh := rpow_le_rpow (hpos j).le hle (hσ i).1.le
      rwa [← rpow_mul (hA j).le, one_div, inv_mul_cancel₀ (hσ i).1.ne', rpow_one] at hh
    have hh := ((le_div_iff₀ (hs j)).mp hj).trans (div_le_div_of_nonneg_left
      (mul_pos (hb i) (rpow_pos_of_pos (ha i j) _)).le (den_pos (σ i) (ha i) hpos) hden)
    apply le_trans _ (single_le_sum (f := fun u => demand (B u) (σ u) (a u) p j)
      (fun u _ => (demand_pos _ (hb u) (ha u) hpos j).le) (mem_univ i))
    unfold demand
    rw [rpow_sub (hpos j), rpow_one]
    have := den_pos (σ i) (ha i) hpos
    have := hpos j
    have := rpow_pos_of_pos (hpos j) (σ i)
    field_simp
    rw [mul_comm (s j)]
    exact hh

end
end CESFisher
