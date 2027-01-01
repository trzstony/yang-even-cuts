import YangEvenCuts.WickConjugationBound
import YangEvenCuts.WickAuxNorm

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem oneBodyTerm_support (i j:Fin d) (n:ℕ) (x:Reused.Fk (Fin d)) (hx:FockDegreeLE n x) :
    FockDegreeLE n (Reused.cre i (Reused.ann j x)) := by
  intro S hS
  rw [Reused.cre_apply]
  by_cases hi:i∈S
  · rw [if_pos hi,Reused.ann_apply]
    by_cases hj:j∈S.erase i
    · rw [if_pos hj,mul_zero]
    · rw [if_neg hj,hx (insert j (S.erase i)) (by
        rw [Finset.card_insert_of_notMem hj,Finset.card_erase_of_mem hi]
        omega),mul_zero,mul_zero]
  · rw [if_neg hi]

theorem physicalOneBody_support (H:Matrix (Fin d) (Fin d) ℂ) (n:ℕ)
    (x:Reused.Fk (Fin d)) (hx:FockDegreeLE n x) :
    FockDegreeLE n (physicalOneBody H x) := by
  rw [physicalOneBody,LinearMap.sum_apply]
  apply FockDegreeLE_sum
  intro i _
  rw [LinearMap.sum_apply]
  apply FockDegreeLE_sum
  intro j _
  rw [LinearMap.smul_apply,mul_apply_eq_comp]
  exact FockDegreeLE_smul _ _ (oneBodyTerm_support i j n x hx)

theorem FockDegreeLE_add {n:ℕ} (x y:Reused.Fk (Fin d)) (hx:FockDegreeLE n x) (hy:FockDegreeLE n y) :
    FockDegreeLE n (x+y) := by
  intro S hS
  rw [PiLp.add_apply,hx S hS,hy S hS,add_zero]

def FockDegreeSubmodule (d n:ℕ) : Submodule ℂ (Reused.Fk (Fin d)) where
  carrier := {x|FockDegreeLE n x}
  zero_mem' := FockDegreeLE_zero n
  add_mem' := fun hx hy=>FockDegreeLE_add _ _ hx hy
  smul_mem' := fun c x hx=>FockDegreeLE_smul c x hx

theorem FockDegreeSubmodule_closed (d n:ℕ) : IsClosed (FockDegreeSubmodule d n : Set (Reused.Fk (Fin d))) :=
  (FockDegreeSubmodule d n).closed_of_finiteDimensional

theorem wickExp_action_band (B:WickOp d) (α:ℝ) (n:ℕ)
    (hB:∀ x:Reused.Fk (Fin d),FockDegreeLE n x→FockDegreeLE n (B x))
    (x:Reused.Fk (Fin d)) (hx:FockDegreeLE n x) :
    FockDegreeLE n (NormedSpace.exp ((α:ℂ) • wickCLM B) x) := by
  let T:WickCLM d:=(α:ℂ) • wickCLM B
  have hs:HasSum (fun k:ℕ=>(k.factorial:ℂ)⁻¹ • T^k) (NormedSpace.exp T):=by
    rw [NormedSpace.exp_eq_tsum ℂ]
    exact (NormedSpace.expSeries_summable' T).hasSum
  have h:HasSum (fun k:ℕ=>(k.factorial:ℂ)⁻¹ • ((T^k) x)) ((NormedSpace.exp T) x):=by
    simpa using (ContinuousLinearMap.apply ℂ _ x).hasSum hs
  have hpow (k:ℕ):FockDegreeLE n ((((α:ℂ) • wickCLM B)^k) x):=by
    induction k with
    | zero=>simpa using hx
    | succ k ih=>
      rw [pow_succ',ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,wickCLM_apply]
      exact FockDegreeLE_smul _ _ (hB _ ih)
  change ((NormedSpace.exp ((α:ℂ) • wickCLM B) : WickCLM d) x) ∈ FockDegreeSubmodule d n
  apply (FockDegreeSubmodule_closed d n).mem_of_tendsto h
  exact Filter.Eventually.of_forall fun s=>FockDegreeLE_sum s _ (fun k _=>FockDegreeLE_smul _ _ (hpow k))

theorem physicalOneBody_exp_band (H:Matrix (Fin d) (Fin d) ℂ) (α:ℝ) (n:ℕ)
    (x:Reused.Fk (Fin d)) (hx:FockDegreeLE n x) :
    FockDegreeLE n (NormedSpace.exp ((α:ℂ) • wickCLM (physicalOneBody H)) x) :=
  wickExp_action_band _ _ _ (fun v hv=>physicalOneBody_support H n v hv) x hx

end
end YangEvenCuts
