import YangEvenCuts.TransportOneStepProjected
import YangEvenCuts.TransportOneStepResidual
import YangEvenCuts.TransportCentralJoint
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {n b:ℕ}
local notation "R" => particleR n b
attribute [local irreducible] transportP transportShift transportB transportJoint transportExtendedRoot twoFormLower pairCentralProj gradeEmbed
set_option maxRecDepth 4096

noncomputable def transportLayerFactor (n b:ℕ) (l:ℤ):ℝ:=Real.sqrt (transportLayerFactorSq n b l)

theorem transport_layer_factor_sq (hb:0<b) (hbn:b<n) (W:ℝ) (hW:0≤W)
    (hsmall:4*(W+1)≤R) (l:ℤ) (hl:|(l:ℝ)|≤W):
    transportLayerFactor n b l^2=transportLayerFactorSq n b l ∧ 1/2≤transportLayerFactor n b l:=by
  have h:1/2≤transportLayerFactorSq n b l:=(transport_factor_bounds hb hbn W hW hsmall l hl).2.2
  unfold transportLayerFactor
  refine ⟨Real.sq_sqrt (by linarith),?_⟩
  exact (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)

-- Shift at a nonnegative step: no support inverse is applied to the
-- target and the square-root inverse estimate allows its kernel.
set_option maxHeartbeats 500000 in
theorem transport_one_step_pos_actual (hb:0<b) (hbn:b<n) (w:Form (2*n) 2) (hw:IsUnit w)
    (W eps:ℝ) (hW:0≤W) (hsmall:4*(W+1)≤R) (heps:0≤eps) (heps1:eps≤1/2)
    (hδeps:2*(W+1)/R≤eps) (l:ℤ) (hl:|(l:ℝ)|≤W) (hl0:0≤l)
    (x:Form (2*n) (2*b)) (hx:pairCentralProj (twoFormLower w) R eps (gradeEmbed x)=gradeEmbed x):
    let P:=transportP w R
    let c:=transportLayerFactor n b l
    let D:=transportExtendedRoot w R eps c
    ‖P (transportShift P l (gradeEmbed x))-transportShift P (l+1) (D (gradeEmbed x))‖≤
      4*transportOneStepError n b W eps*‖gradeEmbed x‖ := by
  dsimp only
  let P:=transportP w R
  let c:=transportLayerFactor n b l
  let D:=transportExtendedRoot w R eps c
  let V:=transportShift P l
  let Q:=transportJoint (b:=b) w R eps
  let err:=transportOneStepError n b W eps
  have hR:0<R:=(transport_particleR_min hb hbn).1
  obtain ⟨hc2,hc⟩:=transport_layer_factor_sq hb hbn W hW hsmall l hl
  have herr:0≤err:=transportOneStepError_nonneg hb hbn W eps hW heps
  have hD:=transportExtendedRoot_lower w R eps c hR heps1 hc
  have hcomm:Q*D=D*Q:=transportJoint_comm_root w R eps c
  have hres (z:PlaneFock n):‖(star P*P) (V (Q z))-V ((D^2) (Q z))‖≤err*‖Q z‖:=by
    have hC:=transportJoint_central (b:=b) w R eps z
    have hG:=transportJoint_grade (b:=b) w R eps z
    obtain ⟨v,hv⟩:=transport_grade_fixed_exists (Q z) hG
    have hh:=transport_positive_residual hb hbn w hw W eps hW hsmall heps hδeps l hl v (by rw [hv]; exact hC)
    dsimp only at hh
    rw [hv] at hh
    change ‖(star P*P) (V (Q z))-V ((transportLayerFactorSq n b l:ℂ) • transportB w R (Q z))‖≤err*‖Q z‖ at hh
    have hsq:=transportExtendedRoot_sq_on w R eps c hR (Q z) hC
    change (D^2) (Q z)=_ at hsq
    rw [hc2] at hsq
    rw [hsq]
    exact hh
  have hQx:Q (gradeEmbed x)=gradeEmbed x:=transportJoint_fix w R eps _ hx (gradeProject_fix x)
  have hh:=@transport_one_step_positive_projected (PlaneFock n) _ _ _ P V Q D (1/4) err (by norm_num) herr hD hcomm (transportJoint_contract (b:=b) w R eps) hres (gradeEmbed x) hQx
  have hV:transportPolar P*V=transportShift P (l+1):=by
    unfold V transportShift
    rw [if_pos hl0,if_pos (by omega : 0≤l+1),show (l+1).toNat=l.toNat+1 by omega,pow_succ']
  have he:transportPolar P (V (D (gradeEmbed x)))=transportShift P (l+1) (D (gradeEmbed x)):=congrArg (fun M:FockOp n=>M (D (gradeEmbed x))) hV
  rw [he] at hh
  change _≤4*err*‖gradeEmbed x‖
  convert hh using 1 <;> ring

set_option maxHeartbeats 500000 in
theorem transport_one_step_neg_actual (hb:0<b) (hbn:b<n) (w:Form (2*n) 2) (hw:IsUnit w)
    (W eps:ℝ) (hW:0≤W) (hsmall:4*(W+1)≤R) (heps:0≤eps) (heps1:eps≤1/2)
    (hδeps:2*(W+1)/R≤eps) (l:ℤ) (hl:|(l:ℝ)|≤W) (hln:l<0)
    (x:Form (2*n) (2*b)) (hx:pairCentralProj (twoFormLower w) R eps (gradeEmbed x)=gradeEmbed x):
    let P:=transportP w R
    let c:=transportLayerFactor n b l
    let D:=transportExtendedRoot w R eps c
    ‖P (transportShift P l (gradeEmbed x))-transportShift P (l+1) (D (gradeEmbed x))‖≤
      4*transportOneStepError n b W eps*‖gradeEmbed x‖ := by
  dsimp only
  let P:=transportP w R
  let c:=transportLayerFactor n b l
  let D:=transportExtendedRoot w R eps c
  let V:=transportShift P (l+1)
  let Q:=transportJoint (b:=b) w R eps
  let err:=transportOneStepError n b W eps
  have hR:0<R:=(transport_particleR_min hb hbn).1
  obtain ⟨hc2,hc⟩:=transport_layer_factor_sq hb hbn W hW hsmall l hl
  have herr:0≤err:=transportOneStepError_nonneg hb hbn W eps hW heps
  have hD:=transportExtendedRoot_lower w R eps c hR heps1 hc
  have hcomm:Q*D=D*Q:=transportJoint_comm_root w R eps c
  have hres (z:PlaneFock n):‖(P*star P) (V (Q z))-V ((D^2) (Q z))‖≤err*‖Q z‖:=by
    have hC:=transportJoint_central (b:=b) w R eps z
    have hG:=transportJoint_grade (b:=b) w R eps z
    obtain ⟨v,hv⟩:=transport_grade_fixed_exists (Q z) hG
    have hh:=transport_negative_residual hb hbn w hw W eps hW hsmall heps hδeps l hl hln v (by rw [hv]; exact hC)
    dsimp only at hh
    rw [hv] at hh
    change ‖(P*star P) (V (Q z))-V ((transportLayerFactorSq n b l:ℂ) • transportB w R (Q z))‖≤err*‖Q z‖ at hh
    have hsq:=transportExtendedRoot_sq_on w R eps c hR (Q z) hC
    change (D^2) (Q z)=_ at hsq
    rw [hc2] at hsq
    rw [hsq]
    exact hh
  have hQx:Q (gradeEmbed x)=gradeEmbed x:=transportJoint_fix w R eps _ hx (gradeProject_fix x)
  have hh:=@transport_one_step_negative_projected (PlaneFock n) _ _ _ P V Q D (1/4) err (by norm_num) herr hD hcomm (transportJoint_contract (b:=b) w R eps) hres (gradeEmbed x) hQx
  have hV:star (transportPolar P)*V=transportShift P l:=by
    unfold V transportShift
    rw [if_neg (by omega:¬0≤l)]
    by_cases h:0≤l+1
    · have hl':l+1=0:=by omega
      rw [if_pos h,hl',Int.toNat_zero,pow_zero,mul_one,show (-l).toNat=1 by omega,pow_one]
    · rw [if_neg h,show (-l).toNat=(-(l+1)).toNat+1 by omega,pow_succ']
  have he:star (transportPolar P) (V (gradeEmbed x))=transportShift P l (gradeEmbed x):=congrArg (fun M:FockOp n=>M (gradeEmbed x)) hV
  rw [he] at hh
  change _≤4*err*‖gradeEmbed x‖
  convert hh using 1 <;> ring

theorem transport_one_step_actual (hb:0<b) (hbn:b<n) (w:Form (2*n) 2) (hw:IsUnit w)
    (W eps:ℝ) (hW:1≤W) (hsmall:4*(W+1)≤R) (heps:0≤eps) (heps1:eps≤1/2)
    (hδeps:2*(W+1)/R≤eps) (hbig:1≤W*Real.sqrt eps)
    (l:ℤ) (hl:|(l:ℝ)|≤W)
    (x:Form (2*n) (2*b)) (hx:pairCentralProj (twoFormLower w) R eps (gradeEmbed x)=gradeEmbed x):
    let P:=transportP w R
    let c:=transportLayerFactor n b l
    let D:=transportExtendedRoot w R eps c
    ‖P (transportShift P l (gradeEmbed x))-transportShift P (l+1) (D (gradeEmbed x))‖≤
      188*W*Real.sqrt eps/R*‖gradeEmbed x‖ := by
  dsimp only
  have hW0:0≤W:=by linarith
  have hh:=transportOneStepError_bound hb hbn W eps hW heps (by linarith) hδeps hbig
  have hcut:4*transportOneStepError n b W eps*‖gradeEmbed x‖≤188*W*Real.sqrt eps/R*‖gradeEmbed x‖:=by
    have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (show 0≤(4:ℝ) by norm_num)) (norm_nonneg (gradeEmbed x))
    convert h using 1 <;> ring
  by_cases hl0:0≤l
  · exact (transport_one_step_pos_actual hb hbn w hw W eps hW0 hsmall heps heps1 hδeps l hl hl0 x hx).trans hcut
  · exact (transport_one_step_neg_actual hb hbn w hw W eps hW0 hsmall heps heps1 hδeps l hl (lt_of_not_ge hl0) x hx).trans hcut

end
end YangEvenCuts
