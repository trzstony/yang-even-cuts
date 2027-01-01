import YangEvenCuts.CommExpSeries
import YangEvenCuts.WickDifferential

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

abbrev WickCLM (d:ℕ):=Reused.Fk (Fin d)→L[ℂ] Reused.Fk (Fin d)

noncomputable def wickCLM (X:WickOp d) : WickCLM d:=X.toContinuousLinearMap

theorem wickCLM_apply (X:WickOp d) (v:Reused.Fk (Fin d)) : wickCLM X v=X v:=rfl

theorem wickCLM_comm (B X:WickOp d) :
    wickCLM (wickComm B X)=commCLM (wickCLM B) (wickCLM X) := by
  ext v
  simp only [wickCLM_apply,wickComm,commCLM_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,LinearMap.sub_apply,mul_apply_eq_comp]

theorem wickCLM_iter_comm (B X:WickOp d) (k:ℕ) :
    wickCLM (((wickCommLinear B)^k) X)=((commCLM (wickCLM B))^k) (wickCLM X) := by
  induction k with
  | zero=>simp
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,pow_succ',ContinuousLinearMap.mul_apply,←ih]
    exact wickCLM_comm B _

theorem wickCLM_conjugate_series (B X:WickOp d) (α:ℝ) (ξ:Reused.Fk (Fin d)) :
    HasSum (fun k:ℕ=>((k.factorial:ℂ)⁻¹*(α:ℂ)^k) • (((wickCommLinear B)^k) X) ξ)
      ((NormedSpace.exp ((α:ℂ) • wickCLM B)*wickCLM X*
        NormedSpace.exp ((-(α:ℂ)) • wickCLM B)) ξ) := by
  have h:=clm_exp_apply (commCLM ((α:ℂ) • wickCLM B)) (wickCLM X)
  rw [commCLM_exp,commCLM_smul] at h
  have he:(-(α:ℂ)) • wickCLM B= -((α:ℂ) • wickCLM B):=by ext x; simp [wickCLM_apply,neg_smul]
  rw [he]
  have hh:=(ContinuousLinearMap.apply ℂ _ ξ).hasSum h
  simp only [ContinuousLinearMap.apply_apply,smul_pow,ContinuousLinearMap.smul_apply,smul_smul,←wickCLM_iter_comm,wickCLM_apply] at hh
  exact hh

end
end YangEvenCuts
