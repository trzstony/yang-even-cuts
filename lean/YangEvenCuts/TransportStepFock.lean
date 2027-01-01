import YangEvenCuts.TransportOneStepActual
import YangEvenCuts.TransportRootExp
import YangEvenCuts.TransportTiltExpansion
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {n b m:ℕ}
attribute [local irreducible] transportP transportShift transportExtendedRoot twoFormLower pairCentralProj gradeProject gradeEmbed transportRootSymbol
set_option maxRecDepth 4096
set_option maxHeartbeats 300000 in
theorem transport_step_fock (hb:0<b) (hbn:b<n) (w:Form (2*n) 2) (hw:IsUnit w)
    (W eps:ℝ) (hW:1≤W) (hsmall:4*(W+1)≤particleR n b) (heps:0≤eps) (heps1:eps≤1/2)
    (hδeps:2*(W+1)/particleR n b≤eps) (hbig:1≤W*Real.sqrt eps)
    (l:ℤ) (hl:|(l:ℝ)|≤W) (x:PlaneFock n)
    (hx:pairCentralProj (twoFormLower w) (particleR n b) eps x=x)
    (hg:gradeProject (2*n) (2*b) x=x):
    let R:=particleR n b
    let P:=transportP w R
    let c:=transportLayerFactor n b l
    ‖P (transportShift P l x)- (c:ℂ) • transportShift P (l+1)
      (transportRootSymbol (twoFormLower w) R 1 x)‖≤188*W*Real.sqrt eps/R*‖x‖:=by
  dsimp only
  obtain ⟨v,hv⟩:=transport_grade_fixed_exists x hg
  have hx':pairCentralProj (twoFormLower w) (particleR n b) eps (gradeEmbed v)=gradeEmbed v:=by rwa [hv]
  have hh:=transport_one_step_actual hb hbn w hw W eps hW hsmall heps heps1 hδeps hbig l hl v hx'
  dsimp only at hh
  rw [hv] at hh
  have hroot:=transportExtendedRoot_exp w (particleR n b) eps (transportLayerFactor n b l) heps1 x hx
  rw [hroot,map_smul] at hh
  unfold transportRootSymbol
  simp only [one_mul]
  exact hh

theorem transport_raise_grade_fixed (w:Form (2*n) 2) (x:PlaneFock n)
    (hx:gradeProject (2*n) (2*m) x=x):
    gradeProject (2*n) (2*(m+1)) (star (twoFormLower w) x)=star (twoFormLower w) x:=by
  obtain ⟨v,hv⟩:=transport_grade_fixed_exists x hx
  rw [←hv,twoForm_creation_grade]
  have he:(2+2*m)=2*(m+1):=by omega
  rw [←gradeEmbed_regrade he]
  exact gradeProject_fix _

theorem transport_move_fock (w:Form (2*n) 2) (a y z:PlaneFock n)
    (ha:gradeProject (2*n) (2*b) a=a) (hy:gradeProject (2*n) (2*m) y=y)
    {k:ℕ} (hz:gradeProject (2*n) (2*k) z=z):
    fullVolume (star (twoFormLower w) a) y z=fullVolume a y (star (twoFormLower w) z):=by
  obtain ⟨x,hx⟩:=transport_grade_fixed_exists a ha
  obtain ⟨v,hv⟩:=transport_grade_fixed_exists y hy
  obtain ⟨u,hu⟩:=transport_grade_fixed_exists z hz
  rw [←hx,←hv,←hu,fullVolume_even_move w x v u,fullVolume_even_move_third w x v u]
end
end YangEvenCuts
