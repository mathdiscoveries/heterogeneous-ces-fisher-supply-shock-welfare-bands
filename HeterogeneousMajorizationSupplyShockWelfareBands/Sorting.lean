/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands.Rank
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Continuity of sorting

For a convergent sequence of finite tuples, eventually every sorting
permutation of a sequence term also sorts the limit, allowing ties.
-/

@[expose] public section
namespace CESFisher

open Real Finset Filter Topology
open scoped Classical ContDiff
noncomputable section
variable {n m : ℕ}


theorem desc_perm (v : Fin m → ℝ) (e : Equiv.Perm (Fin m)) :
    descending (v ∘ e) = descending v := by
  funext j
  exact congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f := v) (σ := e)) j.rev

theorem tendsto_desc {f : ℕ → Fin m → ℝ} {v : Fin m → ℝ} (h : Tendsto f atTop (𝓝 v)) :
    Tendsto (fun t => descending (f t)) atTop (𝓝 (descending v)) := by
  have hh : ∀ᶠ t in atTop, ∀ j k, v k < v j → f t k < f t j := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro k
    by_cases hkj : v k < v j
    · exact ((tendsto_pi_nhds.mp h k).eventually_lt (tendsto_pi_nhds.mp h j) hkj).mono
        fun _ he _ => he
    · exact Eventually.of_forall fun _ h' => (hkj h').elim
  apply tendsto_pi_nhds.mpr
  intro j
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht : ∀ᶠ t in atTop, ∀ k, dist (f t k) (v k) < ε :=
    eventually_all.mpr fun k => Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp h k) ε hε
  filter_upwards [hh,ht] with t hs he
  have hm : Monotone (v ∘ Tuple.sort (f t)) := by
    intro a b hab
    exact le_of_not_gt fun hn => (Tuple.monotone_sort (f t) hab).not_gt (hs _ _ hn)
  have hv := congrFun (Tuple.comp_sort_eq_comp_iff_monotone.mpr hm) j.rev
  change dist (f t (Tuple.sort (f t) j.rev)) ((v ∘ Tuple.sort v) j.rev) < ε
  rw [← hv]
  exact he _

end
end CESFisher
