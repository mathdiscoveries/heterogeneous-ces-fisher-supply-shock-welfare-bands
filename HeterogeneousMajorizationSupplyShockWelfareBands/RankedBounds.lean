/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Rank
public import HeterogeneousMajorizationSupplyShockWelfareBands.Subset
public import Mathlib.Data.Finset.Fin

/-!
# Ranked envelopes

Use the cascade or its negative according to the sign of the next
order statistic. Complementing a binary shock complements the response.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}

variable {d x y : Fin m → ℝ} {R : Fin n → ℝ} {C : Fin n → Fin m → ℝ}

/-- First m differences of successive levels, subtracting the later level from the earlier one. -/
def jumps (m : ℕ) (w : ℕ → ℝ) (j : Fin m) := w j.val - w (j.val+1)

theorem cap_of_selection {w : ℕ → ℝ} {q : ℕ} {b : ℝ}
    (h : ∀ F : Finset (Fin m), F.card ≤ q → ∑ j ∈ F, jumps m w j ≤ b) :
    Cap w m q b := by
  intro F hf hc
  have he := h (F.attachFin hf) (by simpa)
  conv_lhs => rw [← map_valEmbedding_attachFin hf, sum_map]
  exact he

theorem top_nonneg {v : Fin n → ℝ} (hv : ∀ u, 0 ≤ v u) (q : ℕ) : 0 ≤ topProduct v q :=
  prod_nonneg (fun _ _ => hv _)

theorem level_abs {v : Fin n → ℝ} (hv : ∀ u, 0 ≤ v u) {k t} (ht : t < k) :
    |level v k t| = topProduct v t := by
  simp [level, ht, abs_mul, abs_pow, abs_of_nonneg (top_nonneg hv t)]

theorem make_envelope {i : Fin n} {v : Fin n → ℝ} (hv : ∀ u, 0 ≤ v u)
    (he : ∀ u, cut i R u * mass (C u) = v u) :
    Envelope 1 m C (cut i R) (level v (min n m)) := by
  constructor
  · simp [level]
  · intro t _
    simp only [level,one_mul]
    split
    · rw [← mul_assoc]
      exact mul_nonneg (mul_self_nonneg _) (top_nonneg hv t)
    · simp
  intro F hf
  simp only [he,abs_one,one_mul]
  by_cases hn : F.card < n
  · rw [level_abs hv (lt_min hn hf)]
    exact top_prod hv F rfl hn
  have hF : F = univ := eq_univ_of_card F (by
    have := card_le_univ F
    simp at this ⊢
    omega)
  have hi : v i = 0 := by rw [← he]; simp [cut]
  rw [prod_eq_zero (show i ∈ F by simp [hF]) hi]
  exact abs_nonneg _

theorem Envelope.neg {w : ℕ → ℝ} (h : Envelope 1 m C R w) :
    Envelope (-1) m C R (-w) where
  stop := by simp [h.stop]
  sign t ht := by simpa using h.sign t ht
  bound F hf := by simpa using h.bound F hf

/-- Real indicator of the chosen subset of goods. -/
def flag (S : Finset (Fin m)) (j : Fin m) : ℝ := if j ∈ S then 1 else 0

theorem flag_binary (S : Finset (Fin m)) (j) : flag S j = 0 ∨ flag S j = 1 := by
  by_cases h : j ∈ S <;> simp [flag,h]

theorem flag_count (S : Finset (Fin m)) : countOn univ (flag S) = S.card := by
  simp [countOn, flag]

theorem flag_mixed {S : Finset (Fin m)} (hp : 0 < S.card) (hl : S.card < m) :
    Mixed univ (flag S) := by
  obtain ⟨j,hj⟩ := card_pos.mp hp
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (Sᶜ).card by simp [card_compl,hl])
  exact ⟨⟨l,mem_univ _,by simp [flag,mem_compl.mp hl]⟩,
    ⟨j,mem_univ _,by simp [flag,hj]⟩⟩

theorem Responds.compl {S : Finset (Fin m)} (hx : Responds d C R (flag S) x) :
    Responds d C R (flag Sᶜ) (1-x) := by
  change operator d C R (1-x) = _
  rw [map_sub]
  change act d C R 1 - act d C R x = _
  rw [show act d C R x = _ from hx]
  ext j
  by_cases hj : j ∈ S <;> simp [flag,hj]

/-- Convert the selection bound into an inequality for sorted differences. -/
theorem ranked_subset {i : Fin n} {S : Finset (Fin m)} {w : ℕ → ℝ}
    (hd : Admissible d C R) (h : Active C univ) (hp : 0 < S.card) (hl : S.card < m)
    (hx : Responds d C R (flag S) x) (hw : Envelope 1 m C (cut i R) w)
    (hs : ∑ j, jumps m w j = 1) :
    bill (C i) x < (∑ j ∈ first m S.card, descending (jumps m w) j) * mass (C i) := by
  let v := jumps m w
  let L := leaders v S.card
  let c := descending v ⟨S.card,hl⟩
  have hc : L.card = S.card := card_leaders v hl.le
  have hu : (univ : Finset (Fin m)).card = m := by simp
  have hk : 0 < (univ : Finset (Fin m)).card := by rw [hu]; exact hp.trans hl
  obtain ⟨hin,hout⟩ := separation v hl
  rw [← leader_sum]
  rcases le_total 0 c with ht|ht
  · have hb : Cap w m S.card (∑ j ∈ L, v j) := by
      apply cap_of_selection
      exact fun F hf => select_sum hin hout (Or.inr ⟨hf.trans hc.ge,ht⟩)
    have h' := (strict_subset (flag_binary S) hd h hk hx (i := i) (w := w)
      (by rw [hu]; exact hw) (b := ∑ j ∈ L, v j)
      (by rw [hu,flag_count]; exact hb)).2 (flag_mixed hp hl) one_ne_zero
    rwa [one_mul] at h'
  have hb : Cap (-w) m (Sᶜ).card (∑ j ∈ Lᶜ, -v j) := by
    apply cap_of_selection
    intro F hf
    have hh : jumps m (-w) = fun j => -v j := by ext; simp [v,jumps]; ring
    rw [hh]
    exact select_sum (c := -c) (fun j hj => neg_le_neg (hout j (mem_compl.mp hj)))
      (fun j hj => neg_le_neg (hin j (by simpa using hj)))
      (Or.inr ⟨hf.trans (by simp [card_compl,hc]),neg_nonneg.mpr ht⟩)
  have h' := (strict_subset (flag_binary Sᶜ) hd h hk hx.compl (i := i) (w := -w)
    (by rw [hu]; exact hw.neg) (b := ∑ j ∈ Lᶜ, -v j)
    (by rw [hu,flag_count]; exact hb)).2
    (flag_mixed (S := Sᶜ) (by simp [card_compl,hl]) (by rw [card_compl,Fintype.card_fin]; omega)) (by norm_num)
  have hs' : (∑ j ∈ Lᶜ, v j) = 1 - ∑ j ∈ L, v j :=
    eq_sub_of_add_eq ((sum_compl_add_sum L v).trans hs)
  rw [bill_sub, bill_one, sum_neg_distrib, hs'] at h'
  change bill (C i) x < (∑ j ∈ L, v j) * mass (C i)
  linarith

end
end CESFisher
