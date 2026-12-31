/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Cascade
public import Mathlib.Tactic.Linarith

/-!
# Extremal partial sums and products

Compare a selection with a ranked prefix by separating the two set
differences at a common threshold.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}


/-- Indices with zero-based rank below q. -/
def first (m q : ℕ) := univ.filter (fun j : Fin m => j.val < q)

@[simp] theorem mem_first {q : ℕ} {j : Fin m} : j ∈ first m q ↔ j.val < q := by
  simp [first]

theorem card_first {q : ℕ} (h : q ≤ m) : (first m q).card = q := by
  conv_rhs => rw [← card_range q]
  apply card_bij (fun j _ => j.val)
  · simp
  · exact fun _ _ _ _ he => Fin.ext he
  · intro t ht
    exact ⟨⟨t,lt_of_lt_of_le (mem_range.mp ht) h⟩,mem_first.mpr (mem_range.mp ht),rfl⟩

theorem desc_anti (v : Fin m → ℝ) : Antitone (descending v) :=
  fun _ _ h => Tuple.monotone_sort v (Fin.rev_le_iff.mpr (by simpa using h))

theorem desc_eq {v : Fin m → ℝ} (h : Antitone v) : descending v = v := by
  have he : v ∘ Fin.revPerm = v ∘ Tuple.sort v :=
    Tuple.comp_sort_eq_comp_iff_monotone.mpr (fun _ _ hh => h (Fin.rev_le_iff.mpr (by simpa using hh)))
  funext j
  simpa [descending] using congrFun he.symm j.rev

/-- Indices in the first q ranks of v. -/
def leaders (v : Fin m → ℝ) (q : ℕ) := (first m q).map (order v).toEmbedding

theorem card_leaders (v : Fin m → ℝ) {q} (h : q ≤ m) : (leaders v q).card = q := by
  rw [leaders, card_map, card_first h]

theorem leader_sum (v : Fin m → ℝ) (q) :
    ∑ j ∈ leaders v q, v j = ∑ j ∈ first m q, descending v j := by
  rw [leaders, sum_map]; rfl

theorem leader_prod (v : Fin m → ℝ) (q) :
    ∏ j ∈ leaders v q, v j = topProduct v q := by
  rw [leaders, prod_map]; rfl

theorem separation (v : Fin m → ℝ) {q} (h : q < m) :
    (∀ j ∈ leaders v q, descending v ⟨q,h⟩ ≤ v j) ∧
    (∀ j ∉ leaders v q, v j ≤ descending v ⟨q,h⟩) := by
  constructor
  · intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hj
    exact desc_anti v (show k ≤ ⟨q,h⟩ from (mem_first.mp hk).le)
  · intro j hj
    obtain ⟨k,rfl⟩ := (order v).surjective j
    exact desc_anti v (show (⟨q,h⟩ : Fin m) ≤ k from Nat.le_of_not_lt fun hk =>
      hj (mem_map.mpr ⟨k,mem_first.mpr hk,rfl⟩))

theorem select_sum {v : Fin m → ℝ} {S F : Finset (Fin m)} {c : ℝ}
    (hin : ∀ j ∈ S, c ≤ v j) (hout : ∀ j ∉ S, v j ≤ c)
    (hc : (F.card = S.card) ∨ (F.card ≤ S.card ∧ 0 ≤ c)) :
    ∑ j ∈ F, v j ≤ ∑ j ∈ S, v j := by
  have h : ((F \ S).card : ℝ)*c ≤ ((S \ F).card : ℝ)*c := by
    rcases hc with he|⟨he,hc⟩
    · rw [card_sdiff_comm he]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_sdiff_le_card_sdiff_iff.mpr he) hc
  have hl := sum_le_sum (s := F \ S) (fun j hj => hout j (mem_sdiff.mp hj).2)
  have hr := sum_le_sum (s := S \ F) (fun j hj => hin j (mem_sdiff.mp hj).1)
  simp only [sum_const, nsmul_eq_mul] at hl hr
  apply sub_nonpos.mp
  rw [← sum_sdiff_sub_sum_sdiff]
  exact sub_nonpos.mpr (hl.trans (h.trans hr))

theorem top_sum (v : Fin m → ℝ) (F : Finset (Fin m)) {q} (hc : F.card = q) (hq : q < m) :
    ∑ j ∈ F, v j ≤ ∑ j ∈ first m q, descending v j := by
  rw [← leader_sum]
  exact select_sum (separation v hq).1 (separation v hq).2
    (Or.inl (hc.trans (card_leaders v hq.le).symm))

theorem top_prod {v : Fin m → ℝ} (hv : ∀ j, 0 ≤ v j) (F : Finset (Fin m))
    {q} (hc : F.card = q) (hq : q < m) : ∏ j ∈ F, v j ≤ topProduct v q := by
  let S := leaders v q
  let c := descending v ⟨q,hq⟩
  have hp : 0 ≤ c := hv _
  obtain ⟨hin,hout⟩ := separation v hq
  have hl : ∏ j ∈ F \ S, v j ≤ ∏ _j ∈ F \ S, c :=
    Finset.prod_le_prod₀ (fun j _ => hv j) (fun j hj => hout j (mem_sdiff.mp hj).2)
  have hr : ∏ _j ∈ S \ F, c ≤ ∏ j ∈ S \ F, v j :=
    Finset.prod_le_prod₀ (fun _ _ => hp) (fun j hj => hin j (mem_sdiff.mp hj).1)
  rw [prod_const, card_sdiff_comm (show F.card = S.card from hc.trans
    (card_leaders v hq.le).symm)] at hl
  rw [prod_const] at hr
  have he := mul_le_mul_of_nonneg_right (hl.trans hr)
    (prod_nonneg (s := F ∩ S) (fun j _ => hv j))
  rw [show F \ S = F \ (F ∩ S) by ext; simp,
    show S \ F = S \ (F ∩ S) by ext; simp,
    prod_sdiff inter_subset_left, prod_sdiff inter_subset_right] at he
  rw [← leader_prod]
  exact he

end
end CESFisher
