/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Bounds

/-!
# Active sets for the induction

Count shocked active goods and evaluate the response on constant restrictions.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}

variable {d x y : Fin m → ℝ} {R : Fin n → ℝ} {C : Fin n → Fin m → ℝ}
variable {z : Fin m → ℝ} {i : Fin n} {S : Finset (Fin m)} {a b : ℝ} {w : ℕ → ℝ}

/-- Every row is strictly positive precisely on the active goods. -/
def Active (C : Fin n → Fin m → ℝ) (S : Finset (Fin m)) :=
  ∀ u j, 0 < C u j ↔ j ∈ S

/-- Shocked and unshocked goods both occur in the active set. -/
def Mixed (S : Finset (Fin m)) (z : Fin m → ℝ) :=
  (∃ j ∈ S, z j = 0) ∧ (∃ j ∈ S, z j = 1)

/-- Number of shocked active goods. -/
def countOn (S : Finset (Fin m)) (z : Fin m → ℝ) := (S.filter fun j => z j = 1).card

theorem Mixed.size (h : Mixed S z) : 1 < S.card ∧ 0 < countOn S z := by
  obtain ⟨⟨j,hj,h₀⟩,⟨l,hl,h₁⟩⟩ := h
  exact ⟨one_lt_card.mpr ⟨j,hj,l,hl,by rintro rfl; linarith⟩,
    card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,h₁⟩⟩⟩

theorem countOn_erase {j : Fin m} (hj : j ∈ S) (hz : z j = 0 ∨ z j = 1) :
    z j = 0 ∧ countOn (S.erase j) z ≤ countOn S z ∨
    z j = 1 ∧ countOn (S.erase j) z + 1 ≤ countOn S z := by
  unfold countOn
  rw [filter_erase]
  rcases hz with he | he
  · exact Or.inl ⟨he, card_le_card (erase_subset _ _)⟩
  · exact Or.inr ⟨he, (card_erase_add_one (mem_filter.mpr ⟨hj, he⟩)).le⟩

theorem Active.erase (h : Active C S) (j : Fin m) : Active (dropGood j C) (S.erase j) := by
  intro u l
  by_cases hl : l = j <;> simp [dropGood, cut, hl, h u l]

theorem Active.pos (h : Active C S) (hd : Admissible d C R) (hs : 0 < S.card) (u : Fin n) :
    0 < mass (C u) := by
  obtain ⟨j,hj⟩ := card_pos.mp hs
  exact sum_pos' (fun l _ => hd.coeff u l) ⟨j,mem_univ _,(h u j).mpr hj⟩

theorem Active.constant (h : Active C S) (hd : Admissible d C R)
    (hx : Responds d C R z x) {t : ℝ} (ht : ∀ j ∈ S, z j = t) (u : Fin n) :
    bill (C u) x = mass (C u) * t := by
  have he (i) (j) (hj : j ∉ S) : C i j = 0 :=
    le_antisymm (le_of_not_gt (mt (h i j).mp hj)) (hd.coeff i j)
  have hh (i) : bill (C i) z = mass (C i) * t := by
    unfold mass bill
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ S
    · rw [ht j hj]
    · rw [he i j hj, zero_mul, zero_mul]
  suffices x = z by rw [this, hh]
  apply hd.inj
  rw [show act d C R x = _ from hx]
  funext j
  simp only [Pi.mul_apply, act, Pi.one_apply, mul_one, bill_one, hh, mul_add, mul_sum]
  congr 1
  · ring
  apply sum_congr rfl
  intro i _
  by_cases hj : j ∈ S
  · rw [ht j hj]; ring
  · simp [he i j hj]

end
end CESFisher
