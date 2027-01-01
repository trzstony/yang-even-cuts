import YangEvenCuts.TransportShiftH
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {n b:ℕ}
local notation "R" => particleR n b
local notation "σ" => (1-2*(b:ℝ)/n)
attribute [local irreducible] transportB transportP transportShift gradeEmbed
set_option maxHeartbeats 500000 in
theorem transport_shift_refined_physical (hb:0<b) (hbn:b<n) (w:Form (2*n) 2) (hw:IsUnit w)
    (W eps:ℝ) (hW:0≤W) (hsmall:4*(W+1)≤R) (heps:0≤eps)
    (hδeps:2*(W+1)/R≤eps) (l:ℤ) (hl:|(l:ℝ)|≤W)
    (x:Form (2*n) (2*b)) (hx:pairCentralProj (twoFormLower w) R eps (gradeEmbed x)=gradeEmbed x) :
    let V:=transportShift (transportP w R) l
    ‖(transportB w R*V-V*transportB w R-((σ*(l:ℝ)/R:ℝ):ℂ) • V) (gradeEmbed x)‖≤
      (l.natAbs:ℝ)*(20*Real.sqrt eps/R)*‖gradeEmbed x‖ := by
  dsimp only
  let P:=transportP w R
  let c:ℝ:=σ/R
  let M:ℝ:=20*Real.sqrt eps/R
  have hR:0<R:=(transport_particleR_min hb hbn).1
  have he:transportB w R=P*star P:=by unfold transportB P; rfl
  have hc:star P*P-P*star P-(c:ℂ) • 1=((R⁻¹:ℝ):ℂ) • transportH w σ:=by
    rw [←he]
    rw [transport_comm_scale w R hR,transportH,smul_sub,smul_smul,←Complex.ofReal_mul]
    congr 2
    unfold c
    ring
  have hbound (j:ℤ) (hj:|(j:ℝ)|≤W):
      ‖(star P*P-P*star P-(c:ℂ) • 1) (transportShift P j (gradeEmbed x))‖≤M*‖gradeEmbed x‖:=by
    rw [hc,LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le)]
    calc
      _≤R⁻¹*(20*Real.sqrt eps*‖gradeEmbed x‖):=mul_le_mul_of_nonneg_left
        (transport_shift_H_bound hb hbn w hw W eps hW hsmall heps hδeps j hj x hx) (inv_nonneg.mpr hR.le)
      _=_:=by unfold M; ring
  have hM:0≤M:=by unfold M; positivity
  have hh:=transport_refined_signed P c M W hM l hl (gradeEmbed x) hbound
  dsimp only at hh
  change ‖(transportB w R*transportShift P l-transportShift P l*transportB w R-((σ*(l:ℝ)/R:ℝ):ℂ) • transportShift P l) (gradeEmbed x)‖≤_
  rw [show σ*(l:ℝ)/R=(l:ℝ)*c by unfold c; ring]
  rw [he,Complex.ofReal_mul]
  exact hh
end
end YangEvenCuts
