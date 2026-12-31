/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Majorization

/-!
# Strict comparison by summation by parts

Pair an ordered shock with the gap between the cascade and a
permuted elasticity row. Each interior cumulative gap is positive.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}


theorem first_succ {q : ℕ} (hq : q < m) :
    first m (q+1) = insert ⟨q,hq⟩ (first m q) := by
  ext j
  simp [Fin.ext_iff]
  omega

@[simp] theorem first_self (m : ℕ) : first m m = univ := by
  ext; simp

@[simp] theorem first_zero (m : ℕ) : first m 0 = ∅ := by
  ext; simp

theorem strict_weight {w x z : Fin m → ℝ}
    (hs : ∑ j, w j = ∑ j, x j)
    (hd : ∀ q : ℕ, 0 < q → q < m → ∑ j ∈ first m q, x j < ∑ j ∈ first m q, w j)
    (hz : Antitone z) (hne : ∃ j l, z j ≠ z l) : bill x z < bill w z := by
  let D (q : ℕ) := ∑ j ∈ first m q, (w j - x j)
  let Z (q : ℕ) := if h : q < m then z ⟨q,h⟩ else 0
  have dz (j : Fin m) : Z j.val = z j := by simp [Z]
  have hd' (q) (hp : 0 < q) (hl : q < m) : 0 < D q := by
    simpa [D,sum_sub_distrib] using sub_pos.mpr (hd q hp hl)
  have de : D m = 0 := by simp [D,sum_sub_distrib,hs]
  have ds (j : Fin m) : D (j.val+1) = (w j - x j) + D j.val := by
    unfold D
    rw [first_succ j.isLt,sum_insert (by simp)]
  have hle (j : Fin m) (hj : j.val + 1 < m) : Z (j.val+1) ≤ Z j.val := by
    rw [dz,show Z (j.val+1) = z ⟨_,hj⟩ from dz ⟨_,hj⟩]
    exact hz (show j ≤ ⟨_,hj⟩ from Nat.le_succ _)
  have hlt : ∃ j : Fin m, j.val+1 < m ∧ Z (j.val+1) < Z j.val := by
    by_contra! h
    have he (q : ℕ) (hq : q < m) : Z q = Z 0 := by
      induction q with
      | zero => rfl
      | succ q ih =>
        let j : Fin m := ⟨q,by omega⟩
        exact (le_antisymm (hle j hq) (h j hq)).trans (ih (by omega))
    obtain ⟨j,l,hn⟩ := hne
    exact hn (by rw [← dz j,← dz l,he _ j.isLt,he _ l.isLt])
  have hh : 0 < ∑ j : Fin m, D (j.val+1) * (Z j.val - Z (j.val+1)) := by
    apply sum_pos'
    · intro j _
      by_cases hl : j.val + 1 < m
      · exact mul_nonneg (hd' _ (by omega) hl).le (sub_nonneg.mpr (hle j hl))
      rw [show j.val+1 = m by omega,de,zero_mul]
    obtain ⟨j,hj,hj'⟩ := hlt
    exact ⟨j,mem_univ _,mul_pos (hd' _ (by omega) hj) (sub_pos.mpr hj')⟩
  have ht : (∑ j : Fin m, (D j.val * Z j.val - D (j.val+1) * Z (j.val+1))) = 0 := by
    rw [← Finset.sum_range (n := m) (fun t => D t * Z t - D (t+1) * Z (t+1)),
      sum_range_sub',de,show D 0 = 0 by simp [D]]
    ring
  apply sub_pos.mp
  conv_rhs => rw [← add_zero (bill w z - bill x z), ← ht,bill,bill,← sum_sub_distrib,← sum_add_distrib]
  refine hh.trans_eq (sum_congr rfl fun j _ => ?_)
  rw [ds,dz]
  ring

theorem perm_weight {x w : Fin m → ℝ}
    (hu : ∑ j, x j = 1) (hw : ∑ j, w j = 1)
    (hd : ∀ S : Finset (Fin m), 0 < S.card → S.card < m →
      ∑ j ∈ S, x j < ∑ j ∈ first m S.card, w j)
    (e : Equiv.Perm (Fin m)) (z : Fin m → ℝ) (hz : Antitone (z ∘ e))
    (hne : ∃ j l, z j ≠ z l) : bill x z < bill w (z ∘ e) := by
  have he : bill x z = bill (x ∘ e) (z ∘ e) := (Equiv.sum_comp e (fun j => x j * z j)).symm
  rw [he]
  apply strict_weight (hw.trans (hu.symm.trans (Equiv.sum_comp e x).symm)) _ hz
  · obtain ⟨j,l,h⟩ := hne
    exact ⟨e.symm j,e.symm l,by simpa⟩
  intro q hq hl
  have hc : ((first m q).map e.toEmbedding).card = q := by rw [card_map,card_first hl.le]
  have h := hd ((first m q).map e.toEmbedding) (by omega) (by omega)
  rw [hc,sum_map] at h
  exact h

theorem weighted_log {v : Fin m → ℝ} (hv : ∀ j, 0 < v j) (w : Fin m → ℝ) :
    log (∏ j, v j ^ w j) = bill w (log ∘ v) := by
  rw [Real.log_prod (fun j _ => (rpow_pos_of_pos (hv j) _).ne')]
  simp [log_rpow (hv _),bill]

variable [Nonempty (Fin n)] [Nonempty (Fin m)]
variable {B σ : Fin n → ℝ} {a : Fin n → Fin m → ℝ} {s p : Fin m → ℝ}

theorem strict_shock (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hM : PositiveMarket B s a)
    (i : Fin n) {g : Fin m → ℝ} (hg : NonUniformPos g) :
    (∏ j, g (Tuple.sort g j) ^ cascadeVector n m σ i j) < shockRatio B s a σ i g ∧
    shockRatio B s a σ i g < ∏ j, descending g j ^ cascadeVector n m σ i j := by
  obtain ⟨t,_,ht⟩ := intermediate hσ hM i hg.1
  have hm := path_pos hM (log ∘ g) t
  have hw := cascade_unit (m := m) (Fin.pos_iff_nonempty.mpr inferInstance) σ i
  have h := perm_weight (row_unit hσ hm i) hw (fun _ => row_subset hσ hm i)
  obtain ⟨j,l,hjl⟩ := hg.2
  have hj := Real.log_lt_log (hg.1 j) hjl
  constructor
  · apply (Real.log_lt_log_iff (prod_pos (fun k _ => rpow_pos_of_pos (hg.1 _) _))
      (shock_pos hσ hM i hg.1)).mp
    rw [ht,weighted_log (v := fun k => g (Tuple.sort g k)) (fun k => hg.1 _) (cascadeVector n m σ i)]
    have hh := h (Tuple.sort g) (fun k => -log (g k))
      (fun k r hkr => neg_le_neg (Real.log_le_log (hg.1 _) (Tuple.monotone_sort g hkr)))
      ⟨j,l,by simpa using hj.ne⟩
    simpa [bill,Finset.sum_neg_distrib] using hh
  · apply (Real.log_lt_log_iff (shock_pos hσ hM i hg.1)
      (prod_pos (fun k _ => rpow_pos_of_pos (hg.1 _) _))).mp
    rw [ht,weighted_log (v := fun j => g (Tuple.sort g j.rev)) (fun k => hg.1 _) (cascadeVector n m σ i)]
    exact h (order g) (log ∘ g) (fun _ _ hkr => Real.log_le_log (hg.1 _) (desc_anti g hkr))
      ⟨j,l,hj.ne⟩

end
end CESFisher
