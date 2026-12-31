/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Chain

/-!
# Evaluation of the chain

Multiply each limiting column equation by the signed leading product.
Cancellation between consecutive goods leaves the focal buyer's change.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}


theorem product_step (v : Fin n → ℝ) {q : ℕ} (h : q < n) :
    topProduct v (q+1) = descending v ⟨q,h⟩ * topProduct v q := by
  change ∏ j ∈ first n (q+1), descending v j = _
  rw [first_succ h,prod_insert (by simp)]
  rfl

@[simp] theorem product_zero (v : Fin n → ℝ) : topProduct v 0 = 1 := by
  simp [topProduct]

/-- Unsorted coefficients in chain order. -/
def raw (m : ℕ) (σ : Fin n → ℝ) (i : Fin n) :=
  jumps m (level (otherRatios σ i) (min n m))

theorem raw_sorted (m : ℕ) (σ : Fin n → ℝ) (i : Fin n) :
    descending (raw m σ i) = cascadeVector n m σ i := (cascade_diff σ i).symm

variable {σ : Fin n → ℝ} {i : Fin n} {e : Equiv.Perm (Fin m)}
    {z X : Fin m → ℝ} {Y : Fin n → ℝ}

theorem depth_exists (hσ : ∀ u, 0 < σ u ∧ σ u < 1) (i : Fin n) {t : ℕ}
    (ht : t < n) : ∃ u, depth σ i u = t := by
  cases t with
  | zero => exact ⟨i,by simp [depth]⟩
  | succ t => exact ⟨_,(depth_order hσ i ⟨t,by omega⟩ ht).1⟩

/-- Telescope the limiting chain equations to extract the focal response. -/
theorem Limiting.evaluate (h : Limiting (chain σ i e) σ z X Y)
    (hσ : ∀ u, 0 < σ u ∧ σ u < 1) (hm : 0 < m) :
    Y i = bill (raw m σ i) (z ∘ e) := by
  let v := otherRatios σ i
  let k := min n m
  let D := level v k
  let W (t : ℕ) := if ht : t < m then X (e ⟨t,ht⟩) else 0
  have hw (j : Fin m) : W j.val = X (e j) := by simp [W]
  have hk : 0 < k := lt_min (by have := i.isLt; omega) hm
  have hs (j : Fin m) : raw m σ i j * (z ∘ e) j =
      D j.val * W j.val - D (j.val+1) * W (j.val+1) := by
    change (D j.val - D (j.val+1)) * z (e j) = _
    rw [hw]
    by_cases hj : j.val < k
    case neg =>
      simp [D,level,hj,show ¬j.val+1 < k by omega]
    by_cases hl : j.val + 1 < k
    case neg =>
      obtain ⟨u,hu⟩ := depth_exists hσ i (lt_of_lt_of_le hj (min_le_left _ _))
      have hc := h.chain_col j u hj (hu.trans (show j.val = min (j.val+1) (k-1) by omega))
      rw [h.chain_row j u hj hu] at hc
      rw [show D (j.val+1) = 0 by simp [D,level,hl],← hc]
      ring
    have hn := lt_of_lt_of_le hl (min_le_left n m)
    have hm' := lt_of_lt_of_le hl (min_le_right n m)
    let r : Fin n := ⟨j.val,by omega⟩
    let u := order v r
    have hu : depth σ i u = j.val+1 := (depth_order hσ i r hn).1
    have hd : descending v r = ratio (σ u) := (depth_order hσ i r hn).2
    have hc := h.chain_col j u hj (hu.trans (show j.val+1 = min (j.val+1) (k-1) by omega))
    have hy : W (j.val+1) = Y u :=
      (hw ⟨_,hm'⟩).trans (h.chain_row ⟨_,hm'⟩ u hl hu).symm
    have hs : D (j.val+1) = -(D j.val * ratio (σ u)) := by
      simp only [D,level,hj,hl,↓reduceIte,pow_succ]
      rw [product_step v (show j.val < n by omega),show descending v ⟨j.val,r.isLt⟩ = ratio (σ u) from hd]
      ring
    rw [hy,← hc,hs,ratio]
    field_simp [(hσ u).1.ne']
    <;> ring
  have h₀ : W 0 = Y i := (hw ⟨0,hm⟩).trans
    (h.chain_row ⟨0,hm⟩ i hk (by simp [depth])).symm
  unfold bill
  simp_rw [hs]
  rw [← Finset.sum_range (n := m) (fun t => D t * W t - D (t+1) * W (t+1)),
    sum_range_sub',h₀,show D 0 = 1 by simp [D,level,hk],
    show D m = 0 by simp [D,level,k]]
  ring

end
end CESFisher
