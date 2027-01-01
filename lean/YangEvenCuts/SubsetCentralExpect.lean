import YangEvenCuts.SubsetCentralUniform
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
variable {n:ℕ}
attribute [local irreducible] twoFormLower transportP transportB transportSlot pairCentralProj gradeProject

theorem subsetCentral_expect (w:Form (2*n) 2) (hw:IsUnit w) (r j:ℕ) (hr:100≤r)
    (hn:3*r≤n) (hwin:|(j:ℝ)-(r:ℝ)|≤2*Real.sqrt (r:ℝ)+3)
    (X q:PlaneFock n) (hX:gradeProject (2*n) (2*r) X=X) (hNX:‖X‖≤1)
    (u eps:ℝ) (heps:0≤eps) (hcentral:pairCentralProj (twoFormLower w) (particleR n r) eps X=X)
    (hq:gradeProject (2*n) (2*j) q=q) (hnq:‖q‖=1)
    (ζ:ℂ) (hζ:‖ζ‖=1) (d:ℝ) (hd:0≤d)
    (hclose:‖transportSlot w (particleR n r) ((j:ℤ)-r) (transportPhase (twoFormLower w) (particleR n r) u X)-ζ • q‖≤d):
    1-(eps+5/Real.sqrt (r:ℝ)+10*d)≤‖star (transportP w (particleR n r)) q‖^2:=by
  let R:=particleR n r
  let l:ℤ:=(j:ℤ)-r
  let P:=transportP w R
  let X':=transportPhase (twoFormLower w) R u X
  let x:=transportSlot w R l X'
  have hR:0<R:=(transport_particleR_min (by omega:0<r) (by omega:r<n)).1
  obtain ⟨h1,h2,h3,h4⟩:=subsetCentral_indices n r j hr hn hwin
  have hκ:=subsetCentral_kappa_cap n r j hr hn h2.le hwin
  have hK:pairKappa n j≤(2:ℝ)^2*R:=by norm_num; exact hκ
  have hxg:gradeProject (2*n) (2*j) x=x:=by
    unfold x X'
    apply transportSlot_grade (b:=r) (m:=j) w R l (by unfold l; omega)
    exact transport_slot_phase_grade (b:=r) w R u X hX
  have hXN:‖X'‖≤1:=by rw [transportPhase_norm]; exact hNX
  have hx:‖x‖≤1:=(transportSlot_contract _ _ _ _).trans hXN
  have hX'c:pairCentralProj (twoFormLower w) R eps X'=X':=transportPhase_central _ _ _ _ _ hcentral
  have hres:=subset_shift_B_residual w hw R eps hR heps X' hX'c l
  have hl:(l.natAbs:ℝ)=|(j:ℝ)-(r:ℝ)|:=by rw [transport_abs_int]; unfold l; push_cast; rfl
  have hratio:=subsetCentral_W_ratio n r j hr hn hwin
  have hlR:(l.natAbs:ℝ)/R≤5/Real.sqrt (r:ℝ):=by
    rw [hl]
    exact (div_le_div_of_nonneg_right (by linarith :|(j:ℝ)-(r:ℝ)|≤|(j:ℝ)-(r:ℝ)|+1) hR.le).trans hratio
  have hres':‖(P*star P-1) x‖≤eps+5/Real.sqrt (r:ℝ):=by
    have he:transportB w R=P*star P:=by unfold transportB P; rfl
    rw [←he]
    exact (hres.trans (mul_le_of_le_one_right (by positivity) hXN)).trans (by linarith)
  have hcap (y:PlaneFock n) (hy:gradeProject (2*n) (2*j) y=y):‖star P y‖≤2*‖y‖:=
    subset_grade_lower_cap w hw R 2 hR (by norm_num) j h1 h2.le hK y hy
  have hxL:‖star P x‖≤2:=(hcap x hxg).trans (mul_le_of_le_one_right (by norm_num) hx)
  have hqL:‖star P q‖≤2:=by simpa [hnq] using hcap q hq
  have hdif:‖star P x-star P (ζ • q)‖≤2*d:=by
    rw [←map_sub]
    apply (hcap _ (by rw [map_sub,map_smul,hxg,hq])).trans
    exact mul_le_mul_of_nonneg_left hclose (by norm_num)
  have H:=subset_expect_from_residual P x q ζ 2 (eps+5/Real.sqrt (r:ℝ)) d
    (by norm_num) (by positivity) hd hx hnq hζ hres' hclose hxL hqL hdif
  nlinarith only [H]

end YangEvenCuts
