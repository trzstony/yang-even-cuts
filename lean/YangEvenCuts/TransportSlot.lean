import YangEvenCuts.TransportStepFock
import YangEvenCuts.TransportYangRatio
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {n b m:ℕ}
noncomputable def transportSlot (w:Form (2*n) 2) (R:ℝ) (l:ℤ) (x:PlaneFock n):PlaneFock n:=
  transportShift (transportP w R) l x

attribute [local irreducible] transportP transportShift twoFormLower pairCentralProj gradeProject gradeEmbed transportRootSymbol transportPhase
theorem transportSlot_contract (w:Form (2*n) 2) (R:ℝ) (l:ℤ) (x:PlaneFock n):
    ‖transportSlot w R l x‖≤‖x‖:=
  @transportShift_contract (PlaneFock n) _ _ _ (transportP w R) l x

theorem transportSlot_grade (w:Form (2*n) 2) (R:ℝ) (l:ℤ) (hl:(m:ℤ)=b+l)
    (x:PlaneFock n) (hx:gradeProject (2*n) (2*b) x=x):
    gradeProject (2*n) (2*m) (transportSlot w R l x)=transportSlot w R l x:=by
  obtain ⟨a,ha⟩:=transport_grade_fixed_exists x hx
  rw [←ha]
  exact transport_shift_grade_fixed w R l hl a

theorem transport_slot_phase_grade (w:Form (2*n) 2) (R u:ℝ) (x:PlaneFock n)
    (hx:gradeProject (2*n) (2*b) x=x):
    gradeProject (2*n) (2*b) (transportPhase (twoFormLower w) R u x)=transportPhase (twoFormLower w) R u x:=
  @transportPhase_fixed (PlaneFock n) _ _ _ (twoFormLower w) _ R u x (gradeProject_comm_gram w) hx

theorem transport_slot_root_grade (w:Form (2*n) 2) (R t:ℝ) (x:PlaneFock n)
    (hx:gradeProject (2*n) (2*b) x=x):
    gradeProject (2*n) (2*b) (transportRootSymbol (twoFormLower w) R t x)=transportRootSymbol (twoFormLower w) R t x:=
  @transportRootSymbol_fixed (PlaneFock n) _ _ _ (twoFormLower w) _ R t x (gradeProject_comm_gram w) hx

theorem transport_slot_creation_scale (w:Form (2*n) 2) (R:ℝ) (hR:0<R) (x:PlaneFock n):
    (Real.sqrt R:ℂ) • transportP w R x=star (twoFormLower w) x:=by
  rw [transportP_scale,LinearMap.smul_apply,smul_smul,←Complex.ofReal_mul,mul_inv_cancel₀ (Real.sqrt_pos.2 hR).ne']
  simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
theorem transport_slot_creation_step (hb:0<b) (hbn:b<n) (w:Form (2*n) 2) (hw:IsUnit w)
    (W eps:ℝ) (hW:1≤W) (hsmall:4*(W+1)≤particleR n b) (heps:0≤eps) (heps1:eps≤1/2)
    (hδeps:2*(W+1)/particleR n b≤eps) (hbig:1≤W*Real.sqrt eps)
    (l:ℤ) (hl:|(l:ℝ)|≤W) (x:PlaneFock n)
    (hx:pairCentralProj (twoFormLower w) (particleR n b) eps x=x)
    (hg:gradeProject (2*n) (2*b) x=x):
    let R:=particleR n b
    let α:=Real.sqrt R*transportLayerFactor n b l
    ‖star (twoFormLower w) (transportSlot w R l x)-(α:ℂ) •
      transportSlot w R (l+1) (transportRootSymbol (twoFormLower w) R 1 x)‖≤
      188*W*Real.sqrt eps/Real.sqrt R*‖x‖:=by
  dsimp only
  let R:=particleR n b
  let c:=transportLayerFactor n b l
  let P:=transportP w R
  have hR:0<R:=(transport_particleR_min hb hbn).1
  have hh:=transport_step_fock hb hbn w hw W eps hW hsmall heps heps1 hδeps hbig l hl x hx hg
  dsimp only at hh
  have hm:=mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg R)
  change ‖star (twoFormLower w) (transportShift P l x)-((Real.sqrt R*c:ℝ):ℂ) •
    transportShift P (l+1) (transportRootSymbol (twoFormLower w) R 1 x)‖≤188*W*Real.sqrt eps/Real.sqrt R*‖x‖
  rw [←transport_slot_creation_scale w R hR,Complex.ofReal_mul,←smul_smul,←smul_sub,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg R)]
  apply hm.trans
  rw [show Real.sqrt R*(188*W*Real.sqrt eps/R*‖x‖)=188*W*Real.sqrt eps/Real.sqrt R*‖x‖ by
    field_simp
    rw [Real.sq_sqrt hR.le]
    ring]
end
end YangEvenCuts
