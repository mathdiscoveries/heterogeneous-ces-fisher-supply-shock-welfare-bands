/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Partial
public import HeterogeneousMajorizationSupplyShockWelfareBands.Scaling

/-!
# Common equations for infinitesimal and finite changes

In the finite case the transformed row residual measures the change of
expenditure relative to its initial value. The transformed column residual
measures the change of quantity relative to the prescribed multiplier.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}


/-- Use relative changes for finite shocks and their linearization for derivatives. -/
def residual (b : Bool) (t : ℝ) := if b then exp t - 1 else t

/-- Weighted residual equations with initial expenditure matrix E. -/
structure Balance (b : Bool) (E : Fin n → Fin m → ℝ) (σ : Fin n → ℝ)
    (z x : Fin m → ℝ) (y : Fin n → ℝ) : Prop where
  row : ∀ i, ∑ j, E i j * residual b ((1-σ i)*(y i - x j)) = 0
  col : ∀ j, ∑ i, E i j * residual b (σ i*x j + (1-σ i)*y i - z j) = 0

theorem Flow.balance {E : Fin n → Fin m → ℝ} {σ : Fin n → ℝ} {z x : Fin m → ℝ}
    {y : Fin n → ℝ} (h : Flow E σ z x y) : Balance false E σ z x y := by
  constructor
  · intro i
    change ∑ j, E i j * ((1-σ i)*(y i - x j)) = 0
    simp_rw [mul_left_comm (E i _) (1-σ i)]
    rw [← mul_sum]
    have hh := h.row i
    unfold mass bill at hh
    simp only [mul_sub (E i _) (y i),sum_sub_distrib,← sum_mul,hh,sub_self,mul_zero]
  intro j
  simp only [residual,Bool.false_eq_true,↓reduceIte,mul_sub,sum_sub_distrib,← sum_mul,h.col,
    sub_self]

variable [Nonempty (Fin n)] [Nonempty (Fin m)]
variable {B σ : Fin n → ℝ} {a : Fin n → Fin m → ℝ} {s p : Fin m → ℝ}

theorem spend_change (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hM : PositiveMarket B s a)
    {g : Fin m → ℝ} (hg : ∀ j, 0 < g j) (i : Fin n) (j : Fin m) :
    log (spend B (g*s) a σ i j) - log (spend B s a σ i j) =
    (1-σ i) * (log (shockRatio B s a σ i g) -
      (log (price B s a σ j) - log (price B (g*s) a σ j))) := by
  have hN : PositiveMarket B (g*s) a := ⟨hM.1,fun k => mul_pos (hg k) (hM.2.1 k),hM.2.2⟩
  have hs {u} (h : PositiveMarket B u a) :
      log (spend B u a σ i j) = log (B i) + σ i * log (a i j) +
        (1-σ i)*log (price B u a σ j) - log (den (σ i) (a i) (price B u a σ)) := by
    have hp := (price_clears hσ h).1
    have ha := rpow_pos_of_pos (hM.2.2 i j) (σ i)
    have hb := rpow_pos_of_pos (hp j) (1-σ i)
    have hd := den_pos (σ i) (hM.2.2 i) hp
    unfold den at hd ⊢
    unfold spend demand
    rw [mul_div_cancel₀ _ (hp j).ne', log_mul (hM.1 i).ne' (div_pos (mul_pos ha hb) hd).ne',
      log_div (mul_pos ha hb).ne' hd.ne', log_mul ha.ne' hb.ne',
      log_rpow (hM.2.2 i j),log_rpow (hp j)]
    ring
  rw [hs hN,hs hM,shockRatio,log_div (welfare_pos hσ hN i).ne' (welfare_pos hσ hM i).ne',
    log_welfare hσ hN,log_welfare hσ hM]
  field_simp [(sub_pos.mpr (hσ i).2).ne']
  ring

theorem finite_balance (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hM : PositiveMarket B s a)
    {g : Fin m → ℝ} (hg : ∀ j, 0 < g j) :
    ∃ x, Balance true (spend B s a σ) σ (log ∘ g) x
      (fun i => log (shockRatio B s a σ i g)) := by
  have hN : PositiveMarket B (g*s) a := ⟨hM.1,fun k => mul_pos (hg k) (hM.2.1 k),hM.2.2⟩
  let x (j : Fin m) := log (price B s a σ j) - log (price B (g*s) a σ j)
  let y (i : Fin n) := log (shockRatio B s a σ i g)
  have he (i j) : spend B s a σ i j * exp ((1-σ i)*(y i - x j)) =
      spend B (g*s) a σ i j := by
    rw [show (1-σ i)*(y i - x j) = _ from (spend_change hσ hM hg i j).symm,
      exp_sub,exp_log (spend_pos hσ hN i j),exp_log (spend_pos hσ hM i j),
      mul_div_cancel₀ _ (spend_pos hσ hM i j).ne']
  refine ⟨x,?_,?_⟩
  · intro i
    change ∑ j, spend B s a σ i j * residual true ((1-σ i)*(y i-x j)) = 0
    simp only [residual,↓reduceIte,mul_sub (spend B s a σ i _) _ 1,mul_one,he,sum_sub_distrib]
    exact sub_eq_zero.mpr ((spend_mass hσ hN i).trans (spend_mass hσ hM i).symm)
  intro j
  let r := price B s a σ j / (price B (g*s) a σ j * g j)
  have hp := (price_clears hσ hM).1 j
  have hq := (price_clears hσ hN).1 j
  have hf (i) : spend B s a σ i j * exp (σ i*x j + (1-σ i)*y i - log (g j)) =
      spend B (g*s) a σ i j * r := by
    rw [show σ i*x j + (1-σ i)*y i - log (g j) =
      (1-σ i)*(y i-x j) + (x j - log (g j)) by ring, exp_add,← mul_assoc,he]
    unfold x r
    rw [exp_sub,exp_sub,exp_log hp,exp_log hq,exp_log (hg j),div_div]
  change ∑ i, spend B s a σ i j * residual true (σ i*x j + (1-σ i)*y i - log (g j)) = 0
  simp only [residual,↓reduceIte,mul_sub,mul_one,hf,sum_sub_distrib,← sum_mul]
  unfold spend r
  rw [← mul_sum,← mul_sum,(price_clears hσ hN).2,(price_clears hσ hM).2,Pi.mul_apply]
  field_simp [hq.ne',(hg j).ne']
  ring

end
end CESFisher
