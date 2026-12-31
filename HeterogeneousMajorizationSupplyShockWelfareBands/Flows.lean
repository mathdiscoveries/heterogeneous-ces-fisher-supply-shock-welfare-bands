/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Paths

/-!
# Differentiated equilibrium

Express welfare changes as spending averages of negative log price changes.
Each column of expenditures satisfies the differentiated clearing equation.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)]

variable {B σ : Fin n → ℝ} {a : Fin n → Fin m → ℝ} {s p : Fin m → ℝ}

/-- Equilibrium expenditure matrix. -/
def spend (B : Fin n → ℝ) (s : Fin m → ℝ) (a : Fin n → Fin m → ℝ)
    (σ : Fin n → ℝ) (u : Fin n) (j : Fin m) :=
  price B s a σ j * demand (B u) (σ u) (a u) (price B s a σ) j

theorem spend_pos (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hM : PositiveMarket B s a) (i j) :
    0 < spend B s a σ i j :=
  mul_pos ((price_clears hσ hM).1 j)
    (demand_pos _ (hM.1 i) (hM.2.2 i) (price_clears hσ hM).1 j)

theorem spend_mass (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hM : PositiveMarket B s a) (i) :
    mass (spend B s a σ i) = B i :=
  budget_eq _ _ (hM.2.2 i) (price_clears hσ hM).1

/-- Row and column equations for the negative log price derivative x
and log welfare derivative y in direction z. -/
structure Flow (E : Fin n → Fin m → ℝ) (σ : Fin n → ℝ) (z x : Fin m → ℝ)
    (y : Fin n → ℝ) : Prop where
  row : ∀ i, bill (E i) x = mass (E i) * y i
  col : ∀ j, ∑ i, E i j * (σ i * x j + (1-σ i) * y i) = (∑ i, E i j) * z j

theorem market_flow (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hM : PositiveMarket B s a)
    (z : Fin m → ℝ) : ∃ x, Flow (spend B s a σ) σ z x
      (fun i => bill (welfareElasticityRow B s a σ i) z) := by
  let P (r : ℝ) := price B (path s z r) a σ
  let p := price B s a σ
  have he : P 0 = p := by simp [P,p]
  have hp : ∀ j, 0 < p j := (price_clears hσ hM).1
  have hd : DifferentiableAt ℝ P 0 :=
    ((show DifferentiableAt ℝ (fun u => price B u a σ) (path s z 0) by
      rw [path_zero]; exact (price_smooth hσ hM).differentiableAt (by simp)).comp
        0 (path_initial s z).differentiableAt)
  let v := deriv P 0
  have hP : HasDerivAt P v 0 := hd.hasDerivAt
  have hp' : ∀ j, 0 < P 0 j := he.symm ▸ hp
  let x (j : Fin m) := -v j / p j
  let y (i : Fin n) := bill (welfareElasticityRow B s a σ i) z
  let X (i : Fin n) := demand (B i) (σ i) (a i) p
  have hw (i : Fin n) : bill (X i) v = -(B i * y i) := by
    have hden := den_deriv (hM.1 i) (hM.2.2 i) hp' hP (σ i)
    have hl := (((hden.log (den_pos _ (hM.2.2 i) hp').ne').div_const
      (1-σ i)).const_sub (log (B i)))
    have hf : (fun t => log (welfare B (path s z t) a σ i)) =
        fun t => log (B i) - log (den (σ i) (a i) (P t)) / (1-σ i) :=
      funext fun t => log_welfare hσ (path_pos hM z t) i
    have h := log_path_deriv hσ hM i z 0
    rw [hf, path_zero] at h
    have e := h.unique hl
    rw [he] at e
    change y i = _ at e
    rw [e]
    have h₁ := (hM.1 i).ne'
    have h₂ := (den_pos (σ i) (hM.2.2 i) hp).ne'
    have h₃ := sub_ne_zero.mpr (hσ i).2.ne'
    unfold X
    field_simp
  refine ⟨x,?_,?_⟩
  · intro i
    rw [spend_mass hσ hM]
    change bill _ _ = B i * y i
    rw [← neg_neg (B i * y i), ← hw, bill, bill, ← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    change p j * X i j * (-v j / p j) = _
    field_simp [(hp j).ne']
  intro j
  have dc := aggregate_deriv σ hM.1 hM.2.2 hp' hP
  have ef : (fun t => aggregate B σ a (P t)) = path s z :=
    funext fun t => funext (price_clears hσ (path_pos hM z t)).2
  rw [ef] at dc
  have eq := dc.unique (path_initial s z)
  rw [he] at eq
  have ej : ∑ i, response (B i) (σ i) (a i) p v j = s j * z j := congrFun eq j
  have ec : ∑ i, spend B s a σ i j = p j * s j := by
    unfold spend
    rw [← mul_sum,(price_clears hσ hM).2]
  rw [ec,mul_assoc,← ej,mul_sum]
  apply sum_congr rfl
  intro i _
  change p j * X i j * (σ i * (-v j / p j) + (1-σ i) * y i) =
    p j * (-X i j * (σ i * v j / p j + (1-σ i) / B i * bill (X i) v))
  rw [hw]
  field_simp [(hp j).ne',(hM.1 i).ne']
  ring

end
end CESFisher
