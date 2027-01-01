import YangEvenCuts.WickOneBodyExpBand
import YangEvenCuts.WickDerivativeBound

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickCLM_exp_cancel (B:WickOp d) (α:ℝ) (x:Reused.Fk (Fin d)) :
    (NormedSpace.exp ((-(α:ℂ)) • wickCLM B) : WickCLM d)
      ((NormedSpace.exp ((α:ℂ) • wickCLM B) : WickCLM d) x)=x := by
  letI : NormedAlgebra ℚ (WickCLM d) := NormedAlgebra.restrictScalars ℚ ℂ _
  have he:((-(α:ℂ)) • wickCLM B:WickCLM d)= -((α:ℂ) • wickCLM B):=by ext x; simp [wickCLM_apply,neg_smul]
  let T:WickCLM d:=(α:ℂ) • wickCLM B
  rw [he,←ContinuousLinearMap.mul_apply]
  have hc:Commute (-T) T:=(Commute.refl T).neg_left
  have hh:NormedSpace.exp (-T)*NormedSpace.exp T=(1:WickCLM d):=by
    rw [←NormedSpace.exp_add_of_commute hc,neg_add_cancel,NormedSpace.exp_zero]
  change (NormedSpace.exp (-T)*NormedSpace.exp T) x=x
  rw [hh,ContinuousLinearMap.one_apply]

theorem wickOneBody_exp_weight (b:ℝ) {a q:ℕ} (hq:2≤q) (ha:a≤q)
    (hb:0≤b) (hb':b≤1) (hd:b^2*(d:ℝ)≤q)
    (H:Matrix (Fin d) (Fin d) ℂ) (α:ℝ) (hα:0≤α) (v:Form (d+d) a)
    (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeLE (2*q) ξ) :
    ‖(NormedSpace.exp ((α:ℂ) • wickCLM (physicalOneBody H)):WickCLM d) (wickFock b (gradeEmbed v) ξ)‖≤
      (q:ℝ)^(6*a)*‖gradeEmbed v‖*Real.exp (α*(2*(a+1:ℝ)*Real.sqrt (2*wickHSsq H)))*
      ‖(NormedSpace.exp ((α:ℂ) • wickCLM (physicalOneBody H)):WickCLM d) ξ‖ := by
  let B:=physicalOneBody H
  let M:=oneBodyLabelMatrix H
  let η:Reused.Fk (Fin d):=(NormedSpace.exp ((α:ℂ) • wickCLM B):WickCLM d) ξ
  have hη:FockDegreeLE (2*q) η:=physicalOneBody_exp_band H α _ ξ hξ
  have hM:∀ t,wickComm B (wickLetter d t)=wickLetterLinear (fun s=>M s t):=oneBodyLabelMatrix_action H
  let C:ℝ:=(q:ℝ)^(6*a)*‖gradeEmbed v‖*‖η‖
  let K:ℝ:=2*(a+1:ℝ)*Real.sqrt (wickHSsq M)
  have hh:=wickCLM_conjugate_majorant B (wickFock b (gradeEmbed v)) α C K hα (by dsimp [C]; positivity) (by dsimp [K]; positivity) η
    (fun k=>by
      have hh:=wickComm_iter_bound b hq ha hb hb' hd B M hM v k η hη
      exact hh.trans (by dsimp [C,K]; ring_nf; exact le_rfl))
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    show (NormedSpace.exp ((-(α:ℂ)) • wickCLM B):WickCLM d) η=ξ from wickCLM_exp_cancel B α ξ,wickCLM_apply] at hh
  change _≤_
  have he:C*Real.exp (α*K) = (q:ℝ)^(6*a)*‖gradeEmbed v‖*Real.exp (α*(2*(a+1:ℝ)*Real.sqrt (2*wickHSsq H)))*‖η‖:=by
    dsimp [C,K,M]; rw [oneBodyLabelMatrix_HS]; ring
  exact hh.trans_eq he

end
end YangEvenCuts
