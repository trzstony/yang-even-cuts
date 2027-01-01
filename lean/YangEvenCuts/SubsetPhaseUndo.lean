import YangEvenCuts.SubsetClipLog
import YangEvenCuts.TransportCentralResidual
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
variable {n:ℕ}
attribute [local irreducible] twoFormLower gramBasis pairCentralProj transportSymbol transportB

noncomputable def subsetUndo (w:Form (2*n) 2) (R u:ℝ):FockOp n:=
  transportSymbol (twoFormLower w) (fun a=>subsetClipPhase u ((a-1)/R))

theorem subsetUndo_norm (w:Form (2*n) 2) (R u:ℝ) (x:PlaneFock n):
    ‖subsetUndo w R u x‖=‖x‖:=by
  unfold subsetUndo
  exact transportSymbol_unitary _ _ _ (fun i=>subsetClipPhase_norm _ _)

theorem subsetSymbol_undo_inverse {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A:EndOp E) (R u eps:ℝ) (heps:eps≤1/2) (x:E) (hx:pairCentralProj A R eps x=x):
    transportSymbol A (fun a=>subsetClipPhase u ((a-1)/R)) (transportPhase A R u x)=x:=by
  apply (gramBasis A).repr.injective
  ext i
  unfold transportPhase
  rw [transportSymbol_repr,transportSymbol_repr]
  simp only [add_sub_cancel_right]
  let a:=gramEigenvalues A i/R
  let z:ℂ:=(gramBasis A).repr x i
  have H:=pairCentralProj_repr A R eps x i
  rw [hx] at H
  change z=(if 1-eps≤a ∧ a≤1+eps then z else 0) at H
  change subsetClipPhase u a*(Complex.exp (Complex.I*((u*(Real.log a/2):ℝ):ℂ))*z)=z
  split_ifs at H with h
  · rw [subsetClipPhase,subsetClip_id a ⟨by linarith [h.1],by linarith [h.2]⟩,←mul_assoc,←Complex.exp_add]
    have he:Complex.I*((-u*Real.log a/2:ℝ):ℂ)+Complex.I*((u*(Real.log a/2):ℝ):ℂ)=0:=by push_cast; ring
    rw [he,Complex.exp_zero,one_mul]
  · rw [H,mul_zero,mul_zero]

theorem subsetUndo_inverse (w:Form (2*n) 2) (R u eps:ℝ) (heps:eps≤1/2)
    (x:PlaneFock n) (hx:pairCentralProj (twoFormLower w) R eps x=x):
    subsetUndo w R u (transportPhase (twoFormLower w) R u x)=x:=
  subsetSymbol_undo_inverse _ R u eps heps x hx

theorem subsetUndo_residual (w:Form (2*n) 2) (R u c:ℝ) (hR:0<R) (x:PlaneFock n):
    ‖subsetUndo w R u x-subsetClipPhase u c • x‖≤
      |u| *‖transportB w R x-(c:ℂ) • x‖:=by
  apply le_of_sq_le_sq _ (by positivity)
  let A:=twoFormLower w
  let B:=gramBasis A
  rw [←B.repr.norm_map (subsetUndo w R u x-subsetClipPhase u c • x),
    ←B.repr.norm_map (transportB w R x-(c:ℂ) • x),EuclideanSpace.norm_sq_eq,mul_pow,
    EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  change ‖(gramBasis A).repr (subsetUndo w R u x-subsetClipPhase u c • x) i‖^2≤_
  unfold subsetUndo A B
  rw [map_sub,map_sub,map_smul,map_smul,PiLp.sub_apply,PiLp.sub_apply,PiLp.smul_apply,PiLp.smul_apply,
    transportSymbol_repr,add_sub_cancel_right,transportB_repr w R hR]
  let a:=gramEigenvalues (twoFormLower w) i/R
  let z:ℂ:=(gramBasis (twoFormLower w)).repr x i
  change ‖subsetClipPhase u a*z-subsetClipPhase u c*z‖^2≤|u|^2*‖(a:ℂ)*z-(c:ℂ)*z‖^2
  rw [←sub_mul,←sub_mul,norm_mul,norm_mul,mul_pow,mul_pow,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have H:=pow_le_pow_left₀ (norm_nonneg _) (subsetClipPhase_lip u a c) 2
  rw [mul_pow] at H
  exact (mul_le_mul_of_nonneg_right H (sq_nonneg ‖z‖)).trans_eq (by ring)

theorem subsetUndo_close (w:Form (2*n) 2) (R u c eps:ℝ) (hR:0<R) (heps:eps≤1/2)
    (X q:PlaneFock n) (hX:pairCentralProj (twoFormLower w) R eps X=X) (ζ:ℂ) (hζ:‖ζ‖=1)
    (d f:ℝ) (hclose:‖transportPhase (twoFormLower w) R u X-ζ • q‖≤d)
    (hres:‖transportB w R q-(c:ℂ) • q‖≤f):
    ‖X-(ζ*subsetClipPhase u c) • q‖≤d+|u| *f:=by
  let G:=subsetUndo w R u
  let x:=transportPhase (twoFormLower w) R u X
  have he:X-(ζ*subsetClipPhase u c) • q=G (x-ζ • q)+ζ • (G q-subsetClipPhase u c • q):=by
    rw [map_sub,map_smul,smul_sub,smul_smul]
    have hh:G x=X:=subsetUndo_inverse w R u eps heps X hX
    rw [hh]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  rw [subsetUndo_norm,norm_smul,hζ,one_mul]
  exact add_le_add hclose ((subsetUndo_residual w R u c hR q).trans (mul_le_mul_of_nonneg_left hres (abs_nonneg _)))

end YangEvenCuts
