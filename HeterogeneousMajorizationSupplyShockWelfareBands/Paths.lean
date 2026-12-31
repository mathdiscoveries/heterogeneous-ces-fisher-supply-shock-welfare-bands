/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Foundations
public import HeterogeneousMajorizationSupplyShockWelfareBands.RankedBounds

/-!
# Supply paths

The derivative on an exponential supply path pairs the elasticity row
with the direction. The mean value theorem then gives a single intermediate
market for each buyer and finite shock.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}

variable {B σ : Fin n → ℝ} {a : Fin n → Fin m → ℝ} {s p : Fin m → ℝ}

/-- Supply path obtained by adding t times z in log coordinates. -/
def path (s z : Fin m → ℝ) (t : ℝ) (j : Fin m) := s j * exp (t * z j)

@[simp] theorem path_zero (s z : Fin m → ℝ) : path s z 0 = s := by
  ext; simp [path]

theorem path_pos (hM : PositiveMarket B s a) (z : Fin m → ℝ) (t : ℝ) :
    PositiveMarket B (path s z t) a :=
  ⟨hM.1,fun j => mul_pos (hM.2.1 j) (exp_pos _),hM.2.2⟩

theorem path_deriv (s z : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (path s z) (path s z t * z) t := by
  apply hasDerivAt_pi.mpr
  intro j
  simpa [path, mul_assoc] using
    (((hasDerivAt_id' t).mul_const (z j)).exp.const_mul (s j))

theorem path_initial (s z : Fin m → ℝ) : HasDerivAt (path s z) (s*z) 0 := by
  simpa using path_deriv s z 0

variable [Nonempty (Fin n)] [Nonempty (Fin m)]

theorem row_linear (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hM : PositiveMarket B s a)
    (i : Fin n) (z : Fin m → ℝ) :
    fderiv ℝ (fun u => log (welfare B u a σ i)) s (s*z) =
      bill (welfareElasticityRow B s a σ i) z := by
  let L := fderiv ℝ (fun u => log (welfare B u a σ i)) s
  have h (j : Fin m) : L (s*flag {j}) = welfareElasticityRow B s a σ i j := by
    have hd := (log_differentiable hσ hM i).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (path_initial s (flag {j})) ((path_zero _ _).symm)
    have he : path s (flag {j}) =
        fun t l => if l = j then s l * exp t else s l := by
      ext t l
      by_cases hl : l = j <;> simp [path,flag,hl]
    rw [he] at hd
    exact hd.unique (row_deriv hσ hM i j)
  have he : s*z = ∑ j, z j • (s*flag {j}) := by
    ext l
    simp [Finset.sum_apply,flag, mul_ite,mul_comm]
  change L (s*z) = _
  rw [he,map_sum]
  simp [map_smul,h,bill,mul_comm]

theorem log_path_deriv (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hM : PositiveMarket B s a)
    (i : Fin n) (z : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun r => log (welfare B (path s z r) a σ i))
      (bill (welfareElasticityRow B (path s z t) a σ i) z) t := by
  rw [← row_linear hσ (path_pos hM z t)]
  exact (log_differentiable hσ (path_pos hM z t) i).hasFDerivAt.comp_hasDerivAt t
    (path_deriv s z t)

theorem shock_pos (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hM : PositiveMarket B s a)
    (i : Fin n) {g : Fin m → ℝ} (hg : ∀ j, 0 < g j) :
    0 < shockRatio B s a σ i g :=
  div_pos (welfare_pos hσ ⟨hM.1,fun j => mul_pos (hg j) (hM.2.1 j),hM.2.2⟩ i)
    (welfare_pos hσ hM i)

theorem intermediate (hσ : ∀ i, 0 < σ i ∧ σ i < 1) (hM : PositiveMarket B s a)
    (i : Fin n) {g : Fin m → ℝ} (hg : ∀ j, 0 < g j) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, log (shockRatio B s a σ i g) =
      bill (welfareElasticityRow B (path s (log ∘ g) t) a σ i) (log ∘ g) := by
  let z := log ∘ g
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope
    (fun r => log (welfare B (path s z r) a σ i))
    (fun r => bill (welfareElasticityRow B (path s z r) a σ i) z) zero_lt_one
    (fun r _ => (log_path_deriv hσ hM i z r).continuousAt.continuousWithinAt)
    (fun r _ => log_path_deriv hσ hM i z r)
  have h₁ : path s z 1 = g*s := by ext j; simp [path,z,exp_log (hg j),mul_comm]
  refine ⟨t,ht,?_⟩
  have hp := welfare_pos hσ (path_pos hM z 1) i
  rw [h₁] at hp
  rw [shockRatio,log_div hp.ne' (welfare_pos hσ hM i).ne']
  simpa only [h₁,path_zero,sub_zero,div_one] using he.symm

end
end CESFisher
