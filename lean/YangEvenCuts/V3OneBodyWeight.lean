import YangEvenCuts.V3CommBound
import YangEvenCuts.WickOneBodyWeight
namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}
theorem v3_wickOneBody_exp_weight (b B₀:ℝ) {a p q:ℕ} (hp:2≤p) (hpq:p≤q)
    (hlarge:600002≤(p:ℝ)^(1/1000:ℝ)) (hB:(q:ℝ)/4≤B₀) (ha:a≤2*wickJ p)
    (hb:0≤b) (hb':b≤1) (hd:b^2*(d:ℝ)≤q)
    (H:Matrix (Fin d) (Fin d) ℂ) (α:ℝ) (hα:0≤α) (v:Form (d+d) a)
    (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeLE (2*q) ξ) :
    ‖(NormedSpace.exp ((α:ℂ) • wickCLM (physicalOneBody H)):WickCLM d) (wickFock b (gradeEmbed v) ξ)‖≤
      (v3CrudeK p (wickJ p)*wickT B₀ (wickJ p) a)*‖gradeEmbed v‖*Real.exp (α*(2*(a+1:ℝ)*Real.sqrt (2*wickHSsq H)))*
      ‖(NormedSpace.exp ((α:ℂ) • wickCLM (physicalOneBody H)):WickCLM d) ξ‖ := by
  let B:=physicalOneBody H
  let M:=oneBodyLabelMatrix H
  let η:Reused.Fk (Fin d):=(NormedSpace.exp ((α:ℂ) • wickCLM B):WickCLM d) ξ
  have hη:FockDegreeLE (2*q) η:=physicalOneBody_exp_band H α _ ξ hξ
  have hM:∀ t,wickComm B (wickLetter d t)=wickLetterLinear (fun s=>M s t):=oneBodyLabelMatrix_action H
  let C:ℝ:=(v3CrudeK p (wickJ p)*wickT B₀ (wickJ p) a)*‖gradeEmbed v‖*‖η‖
  let K:ℝ:=2*(a+1:ℝ)*Real.sqrt (wickHSsq M)
  have hB0:0<B₀:=by
    have hq:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
    linarith
  have hT:=wickT_pos hB0 (wickStableNumeric hp hlarge).1 a
  have hS:0≤v3CrudeK p (wickJ p):=by unfold v3CrudeK; positivity
  have hh:=wickCLM_conjugate_majorant B (wickFock b (gradeEmbed v)) α C K hα (by dsimp [C]; positivity [hT.le]) (by dsimp [K]; positivity) η
    (fun k=>by
      have hh:=v3_wickComm_iter_bound b B₀ hp hpq hlarge hB ha hb hb' hd B M hM v k η hη
      exact hh.trans (by dsimp [C,K]; ring_nf; exact le_rfl))
  rw [mul_apply_eq_comp,mul_apply_eq_comp,
    show (NormedSpace.exp ((-(α:ℂ)) • wickCLM B):WickCLM d) η=ξ from wickCLM_exp_cancel B α ξ,wickCLM_apply] at hh
  change _≤_
  have he:C*Real.exp (α*K) = (v3CrudeK p (wickJ p)*wickT B₀ (wickJ p) a)*‖gradeEmbed v‖*Real.exp (α*(2*(a+1:ℝ)*Real.sqrt (2*wickHSsq H)))*‖η‖:=by
    dsimp [C,K,M]; rw [oneBodyLabelMatrix_HS]; ring
  exact hh.trans_eq he


end
end YangEvenCuts
