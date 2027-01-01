import YangEvenCuts.TransportPhysicalRefine
import YangEvenCuts.TransportOneStepNumeric
import YangEvenCuts.TransportScalarResidual
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {n b:ℕ}
local notation "R" => particleR n b
local notation "σ" => (1-2*(b:ℝ)/n)

theorem transport_abs_int (l:ℤ) : (l.natAbs:ℝ)=|(l:ℝ)|:=by
  rw [Nat.cast_natAbs,Int.cast_abs]

attribute [local irreducible] transportB transportP transportShift gradeEmbed
set_option maxHeartbeats 400000 in
theorem transport_positive_residual (hb:0<b) (hbn:b<n) (w:Form (2*n) 2) (hw:IsUnit w)
    (W eps:ℝ) (hW:0≤W) (hsmall:4*(W+1)≤R) (heps:0≤eps) (hδeps:2*(W+1)/R≤eps)
    (l:ℤ) (hl:|(l:ℝ)|≤W) (x:Form (2*n) (2*b))
    (hx:pairCentralProj (twoFormLower w) R eps (gradeEmbed x)=gradeEmbed x) :
    let P:=transportP w R
    let V:=transportShift P l
    ‖(star P*P) (V (gradeEmbed x))-V ((transportLayerFactorSq n b l:ℂ) • transportB w R (gradeEmbed x))‖≤
      transportOneStepError n b W eps*‖gradeEmbed x‖ := by
  dsimp only
  let P:=transportP w R
  let B:=transportB w R
  let V:=transportShift P l
  let y:=gradeEmbed x
  have hR:0<R:=(transport_particleR_min hb hbn).1
  have href:=transport_shift_refined_physical hb hbn w hw W eps hW hsmall heps hδeps l hl x hx
  dsimp only at href
  have hr:‖B (V y)-V (B y)-((σ*(l:ℝ)/R:ℝ):ℂ) • V y‖≤(l.natAbs:ℝ)*(20*Real.sqrt eps/R)*‖y‖:=by
    simpa only [B,V,P,y,LinearMap.sub_apply,mul_apply_eq_comp,LinearMap.smul_apply] using href
  have hH:=transport_shift_H_bound hb hbn w hw W eps hW hsmall heps hδeps l hl x hx
  have hS:star P*P-(transportB w R)=((R⁻¹:ℝ):ℂ) • transportC w:=transport_comm_scale w R hR
  have hSx:=congrArg (fun M:FockOp n=>M (V y)) hS
  change (star P*P) (V y)-B (V y)=((R⁻¹:ℝ):ℂ) • transportC w (V y) at hSx
  have he:(star P*P) (V y)-V (B y)-((σ*((l:ℝ)+1)/R:ℝ):ℂ) • V y=
      (B (V y)-V (B y)-((σ*(l:ℝ)/R:ℝ):ℂ) • V y)+((R⁻¹:ℝ):ℂ) • transportH w σ (V y):=by
    rw [show (star P*P) (V y)=B (V y)+((R⁻¹:ℝ):ℂ) • transportC w (V y) from (sub_eq_iff_eq_add.mp hSx).trans (add_comm _ _)]
    unfold transportH
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,smul_sub,smul_smul,←Complex.ofReal_mul]
    rw [show σ*((l:ℝ)+1)/R=σ*(l:ℝ)/R+R⁻¹*σ by ring,Complex.ofReal_add,add_smul]
    abel
  have hr':‖(star P*P) (V y)-V (B y)-((σ*((l:ℝ)+1)/R:ℝ):ℂ) • V y‖≤
      ((W+1)*20*Real.sqrt eps/R)*‖y‖:=by
    rw [he]
    have hH':‖((R⁻¹:ℝ):ℂ) • transportH w σ (V y)‖≤(20*Real.sqrt eps/R)*‖y‖:=by
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le)]
      have hh:=mul_le_mul_of_nonneg_left hH (inv_nonneg.mpr hR.le)
      convert hh using 1 <;> ring
    have hnabs:(l.natAbs:ℝ)≤W:=by rw [transport_abs_int]; exact hl
    have hnon:0≤20*Real.sqrt eps/R*‖y‖:=by positivity
    have hh:=mul_le_mul_of_nonneg_right hnabs hnon
    apply (norm_add_le _ _).trans
    calc
      _ ≤ (l.natAbs:ℝ)*(20*Real.sqrt eps/R)*‖y‖+(20*Real.sqrt eps/R)*‖y‖:=add_le_add hr hH'
      _ = ((l.natAbs:ℝ)+1)*(20*Real.sqrt eps/R*‖y‖):=by ring
      _ ≤ (W+1)*(20*Real.sqrt eps/R*‖y‖):=mul_le_mul_of_nonneg_right (by linarith only [hnabs]) hnon
      _ = _:=by ring
  have hB:‖B y-y‖≤eps*‖y‖:=by
    simpa only [LinearMap.sub_apply,one_apply_eq_self] using transport_central_B_residual w R eps hR heps y hx
  have hh:=transport_residual_change_factor B (star P*P) V (σ*((l:ℝ)+1)/R) (transportLayerFactorSq n b l)
    ((W+1)*20*Real.sqrt eps/R) eps (by positivity) heps
    (transportShift_contract P l) y hB hr'
  obtain ⟨h₁,h₂,_⟩:=transport_factor_bounds hb hbn W hW hsmall l hl
  change ‖(star P*P) (V y)-V ((transportLayerFactorSq n b l:ℂ) • B y)‖≤_
  apply hh.trans
  unfold transportOneStepError
  exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_right h₁ heps,h₂]) (norm_nonneg _)

set_option maxHeartbeats 400000 in
theorem transport_negative_residual (hb:0<b) (hbn:b<n) (w:Form (2*n) 2) (hw:IsUnit w)
    (W eps:ℝ) (hW:0≤W) (hsmall:4*(W+1)≤R) (heps:0≤eps) (hδeps:2*(W+1)/R≤eps)
    (l:ℤ) (hl:|(l:ℝ)|≤W) (hln:l<0) (x:Form (2*n) (2*b))
    (hx:pairCentralProj (twoFormLower w) R eps (gradeEmbed x)=gradeEmbed x) :
    let P:=transportP w R
    let V:=transportShift P (l+1)
    ‖(P*star P) (V (gradeEmbed x))-V ((transportLayerFactorSq n b l:ℂ) • transportB w R (gradeEmbed x))‖≤
      transportOneStepError n b W eps*‖gradeEmbed x‖ := by
  dsimp only
  let P:=transportP w R
  let B:=transportB w R
  let V:=transportShift P (l+1)
  let y:=gradeEmbed x
  have hR:0<R:=(transport_particleR_min hb hbn).1
  have hl0: (l:ℝ)≤0:=by exact_mod_cast hln.le
  have hl1: (l:ℝ)+1≤0:=by exact_mod_cast (show l+1≤0 by omega)
  have hl':|((l+1:ℤ):ℝ)|≤W:=by
    push_cast
    rw [abs_of_nonpos hl1]
    rw [abs_of_nonpos hl0] at hl
    linarith
  have href:=transport_shift_refined_physical hb hbn w hw W eps hW hsmall heps hδeps (l+1) hl' x hx
  dsimp only at href
  have hr:‖B (V y)-V (B y)-((σ*((l:ℝ)+1)/R:ℝ):ℂ) • V y‖≤((W+1)*20*Real.sqrt eps/R)*‖y‖:=by
    have hh:‖B (V y)-V (B y)-((σ*((l:ℝ)+1)/R:ℝ):ℂ) • V y‖≤((l+1).natAbs:ℝ)*(20*Real.sqrt eps/R)*‖y‖:=by
      simpa only [B,V,P,y,LinearMap.sub_apply,mul_apply_eq_comp,LinearMap.smul_apply,Int.cast_add,Int.cast_one] using href
    have hnabs:((l+1).natAbs:ℝ)≤W:=by rw [transport_abs_int]; exact hl'
    apply hh.trans
    have hh':((l+1).natAbs:ℝ)≤W+1:=by linarith
    have h:=mul_le_mul_of_nonneg_right hh' (show 0≤20*Real.sqrt eps/R*‖y‖ by positivity)
    calc
      _ ≤ ((W+1)*(20*Real.sqrt eps/R*‖y‖)):=by simpa only [mul_assoc] using h
      _ = _:=by ring
  have hB:‖B y-y‖≤eps*‖y‖:=by
    simpa only [LinearMap.sub_apply,one_apply_eq_self] using transport_central_B_residual w R eps hR heps y hx
  have hh:=transport_residual_change_factor B B V (σ*((l:ℝ)+1)/R) (transportLayerFactorSq n b l)
    ((W+1)*20*Real.sqrt eps/R) eps (by positivity) heps
    (transportShift_contract P (l+1)) y hB hr
  obtain ⟨h₁,h₂,_⟩:=transport_factor_bounds hb hbn W hW hsmall l hl
  have hB':P*star P=B:=by unfold P B transportB; rfl
  rw [show transportP w R*star (transportP w R)=B from hB']
  change ‖B (V y)-V ((transportLayerFactorSq n b l:ℂ) • B y)‖≤_
  apply hh.trans
  unfold transportOneStepError
  exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_right h₁ heps,h₂]) (norm_nonneg _)
end
end YangEvenCuts
