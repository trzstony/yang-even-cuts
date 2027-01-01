import YangEvenCuts.TransportLayerNorm
import YangEvenCuts.PairCentralEventual
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n:ℕ}

theorem transport_B_eq_scaled (w:Form (2*n) 2) (R:ℝ) (hR:0<R):
    transportB w R=((R⁻¹:ℝ):ℂ) • alN (twoFormLower w) := by
  have h:(((Real.sqrt R)⁻¹:ℝ):ℂ)*(((Real.sqrt R)⁻¹:ℝ):ℂ)=((R⁻¹:ℝ):ℂ):=by
    rw [←Complex.ofReal_mul,←mul_inv_rev,Real.mul_self_sqrt hR.le]
  unfold transportB transportP normalizedLower alN
  simp only [star_star,star_smul,Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,mul_smul_comm,smul_smul,h]

theorem transportB_repr (w:Form (2*n) 2) (R:ℝ) (hR:0<R) (x:PlaneFock n)
    (i:Fin (Module.finrank ℂ (PlaneFock n))) :
    (gramBasis (twoFormLower w)).repr (transportB w R x) i =
      ((gramEigenvalues (twoFormLower w) i/R:ℝ):ℂ)*(gramBasis (twoFormLower w)).repr x i := by
  rw [transport_B_eq_scaled w R hR,show alN (twoFormLower w)=spectralDiag (twoFormLower w) (fun z=>z-1) by
    exact transport_gram_diag _,
    LinearMap.smul_apply,map_smul,PiLp.smul_apply,smul_eq_mul,spectralDiag_repr,add_sub_cancel_right]
  push_cast
  ring

theorem transport_central_B_residual (w:Form (2*n) 2) (R eps:ℝ) (hR:0<R) (heps:0≤eps)
    (x:PlaneFock n) (hx:pairCentralProj (twoFormLower w) R eps x=x) :
    ‖(transportB w R-1) x‖≤eps*‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  let basis:=gramBasis (twoFormLower w)
  rw [←basis.repr.norm_map ((transportB w R-1) x),←basis.repr.norm_map x,EuclideanSpace.norm_sq_eq,
    mul_pow,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change ‖(gramBasis (twoFormLower w)).repr ((transportB w R-1) x) i‖^2≤_
  rw [LinearMap.sub_apply,one_apply_eq_self,map_sub,PiLp.sub_apply,transportB_repr w R hR]
  let z:ℂ:=(gramBasis (twoFormLower w)).repr x i
  let a:ℝ:=gramEigenvalues (twoFormLower w) i/R
  change ‖(a:ℂ)*z-z‖^2≤_
  rw [show (a:ℂ)*z-z=((a-1:ℝ):ℂ)*z by push_cast; ring,norm_mul,mul_pow]
  have hb:=congrArg (fun y:PlaneFock n=>(gramBasis (twoFormLower w)).repr y i) hx
  rw [pairCentralProj_repr] at hb
  split_ifs at hb with h
  · have hh:|a-1|≤eps:=abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hh 2) (sq_nonneg _)
  · have hz:z=0:=hb.symm
    simp [hz] <;> positivity

attribute [local irreducible] transportB transportShift transportP
set_option maxHeartbeats 500000 in
theorem transport_shift_E_bound (w:Form (2*n) 2) (hw:IsUnit w) (R eps δ:ℝ)
    (hR:0<R) (heps:0≤eps) (hδ:0≤δ)
    (x:PlaneFock n) (hx:pairCentralProj (twoFormLower w) R eps x=x) (l:ℤ) :
    ‖transportE w R δ (transportShift (transportP w R) l x)‖≤
      (eps+2*δ+(l.natAbs:ℝ)/R)*‖x‖ := by
  let V:=transportShift (transportP w R) l
  let B:=transportB w R
  have H:transportE w R δ (V x)=(-V ((B-1) x))+((2*δ:ℝ):ℂ) • V x-
      (B*V-V*B) x:=by
    change (((1+2*δ:ℝ):ℂ) • 1-B) (V x)=_
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,map_sub,mul_apply_eq_comp,Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul]
    simp only [LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self]
    abel
  rw [H]
  have h₁:‖-V ((B-1) x)‖≤eps*‖x‖:=by rw [norm_neg]; exact (transportShift_contract _ _ _).trans (transport_central_B_residual w R eps hR heps x hx)
  have h₂:‖((2*δ:ℝ):ℂ) • V x‖≤(2*δ)*‖x‖:=by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (transportShift_contract _ _ _) (by positivity)
  have h₃:=transport_rough_physical w hw R hR l x
  change ‖(B*V-V*B) x‖≤_ at h₃
  calc
    _≤‖-V ((B-1) x)+((2*δ:ℝ):ℂ) • V x‖+‖(B*V-V*B) x‖:=norm_sub_le _ _
    _≤(‖-V ((B-1) x)‖+‖((2*δ:ℝ):ℂ) • V x‖)+‖(B*V-V*B) x‖:=add_le_add_left (norm_add_le _ _) _
    _≤_:=by linarith only [h₁,h₂,h₃]

end
end YangEvenCuts
