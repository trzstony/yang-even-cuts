import YangEvenCuts.TransportCentralResidual
import YangEvenCuts.TransportLayerConditions
import YangEvenCuts.TransportSignedGrade
import YangEvenCuts.TransportRefinedSigned
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {n b:ℕ}
local notation "R" => particleR n b
local notation "σ" => (1-2*(b:ℝ)/n)

theorem transport_shift_H_bound (hb:0<b) (hbn:b<n) (w:Form (2*n) 2) (hw:IsUnit w)
    (W eps:ℝ) (hW:0≤W) (hsmall:4*(W+1)≤R) (heps:0≤eps)
    (hδeps:2*(W+1)/R≤eps) (l:ℤ) (hl:|(l:ℝ)|≤W)
    (x:Form (2*n) (2*b)) (hx:pairCentralProj (twoFormLower w) R eps (gradeEmbed x)=gradeEmbed x) :
    ‖transportH w σ (transportShift (transportP w R) l (gradeEmbed x))‖≤
      20*Real.sqrt eps*‖gradeEmbed x‖ := by
  let δ:=2*(W+1)/R
  let y:=transportShift (transportP w R) l (gradeEmbed x)
  have hR:0<R:=(transport_particleR_min hb hbn).1
  obtain ⟨m,hm,hm1,hmn,hδ,hδ',hκ,ha,ha',hoff⟩:=transport_layer_conditions hb hbn W hW hsmall l hl
  have hy:gradeProject (2*n) (2*m) y=y:=transport_shift_grade_fixed w R l hm x
  have hyn:‖y‖≤‖gradeEmbed x‖:=transportShift_contract _ _ _
  have hh:‖transportE w R δ y‖≤(eps+2*δ+(l.natAbs:ℝ)/R)*‖gradeEmbed x‖:=
    transport_shift_E_bound w hw R eps δ hR heps hδ _ hx l
  have hl' : (l.natAbs:ℝ)≤W:=by
    rw [Nat.cast_natAbs,Int.cast_abs]
    exact hl
  have hwidth:(l.natAbs:ℝ)/R≤δ/2:=by
    unfold δ
    rw [show 2*(W+1)/R/2=(W+1)/R by ring]
    exact div_le_div_of_nonneg_right (by linarith) hR.le
  have hh':‖transportE w R δ y‖≤(4*eps)*‖gradeEmbed x‖:=
    hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hwidth,hδeps,heps]) (norm_nonneg _))
  have hbound:=transport_layer_norm_from_E hb hbn hm1 hmn w hw δ hδ hδ' hκ ha ha' hoff
    y hy (4*eps) ‖gradeEmbed x‖ (by positivity) (norm_nonneg _) hyn hh'
  rw [Real.sqrt_mul (by norm_num : 0≤(4:ℝ)),show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]] at hbound
  linarith only [hbound]

end
end YangEvenCuts
