import YangEvenCuts.TransportGradeDomination
import YangEvenCuts.PairCentralEventual
import YangEvenCuts.TransportCentralResidual
namespace YangEvenCuts
open scoped InnerProductSpace BigOperators
section
variable {n b:ℕ}

noncomputable def transportJoint (w:Form (2*n) 2) (R eps:ℝ) : FockOp n:=
  pairCentralProj (twoFormLower w) R eps*gradeProject (2*n) (2*b)

theorem transportPairCentral_contract (w:Form (2*n) 2) (R eps:ℝ) (x:PlaneFock n):
    ‖pairCentralProj (twoFormLower w) R eps x‖≤‖x‖:=by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [←(gramBasis (twoFormLower w)).repr.norm_map (pairCentralProj (twoFormLower w) R eps x),
    ←(gramBasis (twoFormLower w)).repr.norm_map x,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  rw [pairCentralProj_repr]
  split_ifs <;> simp

attribute [local irreducible] gradeProject pairCentralProj twoFormLower
set_option maxHeartbeats 300000 in
set_option maxRecDepth 4096 in
theorem transportJoint_contract (w:Form (2*n) 2) (R eps:ℝ) (x:PlaneFock n):
    ‖transportJoint (b:=b) w R eps x‖≤‖x‖:=by
  unfold transportJoint
  rw [mul_apply_eq_comp]
  exact (transportPairCentral_contract w R eps (gradeProject (2*n) (2*b) x)).trans (transport_gradeProject_contract (d:=2*n) (k:=2*b) x)

theorem transportJoint_central (w:Form (2*n) 2) (R eps:ℝ) (x:PlaneFock n):
    pairCentralProj (twoFormLower w) R eps (transportJoint (b:=b) w R eps x)=transportJoint (b:=b) w R eps x:=by
  unfold transportJoint
  rw [mul_apply_eq_comp,pairCentralProj_idem]

set_option maxHeartbeats 300000 in
set_option maxRecDepth 4096 in
theorem transportJoint_grade (w:Form (2*n) 2) (R eps:ℝ) (x:PlaneFock n):
    gradeProject (2*n) (2*b) (transportJoint (b:=b) w R eps x)=transportJoint (b:=b) w R eps x:=by
  unfold transportJoint
  rw [mul_apply_eq_comp]
  have hc:gradeProject (2*n) (2*b)*pairCentralProj (twoFormLower w) R eps=
      pairCentralProj (twoFormLower w) R eps*gradeProject (2*n) (2*b):=by
    unfold pairCentralProj
    exact spectralDiag_commutes_operator _ _ _ (gradeProject_comm_gram (k:=2*b) w)
  have hh:=congrArg (fun A:FockOp n=>A (gradeProject (2*n) (2*b) x)) hc
  change gradeProject (2*n) (2*b) (pairCentralProj (twoFormLower w) R eps (gradeProject (2*n) (2*b) x))=
    pairCentralProj (twoFormLower w) R eps (gradeProject (2*n) (2*b) (gradeProject (2*n) (2*b) x)) at hh
  rwa [transport_gradeProject_square] at hh

theorem transportJoint_fix (w:Form (2*n) 2) (R eps:ℝ) (x:PlaneFock n)
    (hC:pairCentralProj (twoFormLower w) R eps x=x) (hG:gradeProject (2*n) (2*b) x=x):
    transportJoint (b:=b) w R eps x=x:=by
  unfold transportJoint
  rw [mul_apply_eq_comp,hG,hC]

-- Extend the central square root by 1 outside the spectral window,
-- so the square-root Sylvester inverse may be applied on the full Fock space.
noncomputable def transportExtendedRoot (w:Form (2*n) 2) (R eps c:ℝ):FockOp n:=
  spectralDiag (twoFormLower w) (fun z=>if 1-eps≤(z-1)/R ∧ (z-1)/R≤1+eps then c*Real.sqrt ((z-1)/R) else 1)

theorem transportExtendedRoot_lower (w:Form (2*n) 2) (R eps c:ℝ) (hR:0<R)
    (heps:eps≤1/2) (hc:1/2≤c) (x:PlaneFock n):
    (1/4:ℝ)*‖x‖^2≤(Inner.inner ℂ x (transportExtendedRoot w R eps c x)).re:=by
  unfold transportExtendedRoot
  rw [spectralDiag_quadratic,←(gramBasis (twoFormLower w)).repr.norm_map x,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simp only [add_sub_cancel_right]
  split_ifs with h
  · have hs:0≤gramEigenvalues (twoFormLower w) i/R:=div_nonneg (gramEigenvalues_nonneg _ _) hR.le
    have hsq:1/2≤Real.sqrt (gramEigenvalues (twoFormLower w) i/R):=by
      apply (Real.le_sqrt (by norm_num) hs).2
      linarith [h.1]
    nlinarith only [mul_le_mul hc hsq (by norm_num:0≤(1/2:ℝ)) (show 0≤c by linarith)]
  · norm_num

theorem transportJoint_comm_root (w:Form (2*n) 2) (R eps c:ℝ):
    transportJoint (b:=b) w R eps*transportExtendedRoot w R eps c=
    transportExtendedRoot w R eps c*transportJoint (b:=b) w R eps := by
  unfold transportJoint transportExtendedRoot
  have h₁:=spectralDiag_commutes_operator (twoFormLower w) (gradeProject (2*n) (2*b))
    (fun z=>if 1-eps≤(z-1)/R ∧ (z-1)/R≤1+eps then c*Real.sqrt ((z-1)/R) else 1)
    (gradeProject_comm_gram w)
  have h₂:Commute (pairCentralProj (twoFormLower w) R eps)
      (spectralDiag (twoFormLower w) (fun z=>if 1-eps≤(z-1)/R ∧ (z-1)/R≤1+eps then c*Real.sqrt ((z-1)/R) else 1)):=by
    unfold Commute SemiconjBy pairCentralProj
    rw [spectralDiag_mul,spectralDiag_mul]
    apply spectralDiag_congr
    intro i
    ring
  rw [mul_assoc,h₁,←mul_assoc,h₂.eq,mul_assoc]

theorem transportExtendedRoot_sq_on (w:Form (2*n) 2) (R eps c:ℝ) (hR:0<R)
    (x:PlaneFock n) (hC:pairCentralProj (twoFormLower w) R eps x=x):
    ((transportExtendedRoot w R eps c)^2) x=((c^2:ℝ):ℂ) • transportB w R x:=by
  rw [pow_two,transportExtendedRoot,spectralDiag_mul,transport_B_eq_scaled w R hR,LinearMap.smul_apply,smul_smul,←Complex.ofReal_mul]
  rw [show alN (twoFormLower w)=spectralDiag (twoFormLower w) (fun z=>z-1) from transport_gram_diag _]
  apply (gramBasis (twoFormLower w)).repr.injective
  ext i
  rw [spectralDiag_repr,map_smul,PiLp.smul_apply,smul_eq_mul,spectralDiag_repr,add_sub_cancel_right]
  simp only [add_sub_cancel_right]
  have hh:=congrArg (fun y:PlaneFock n=>(gramBasis (twoFormLower w)).repr y i) hC
  rw [pairCentralProj_repr] at hh
  split_ifs at hh with h
  · rw [if_pos h]
    have hsq:0≤gramEigenvalues (twoFormLower w) i/R:=div_nonneg (gramEigenvalues_nonneg _ _) hR.le
    have he:(c*Real.sqrt (gramEigenvalues (twoFormLower w) i/R))*(c*Real.sqrt (gramEigenvalues (twoFormLower w) i/R))=
        (c^2*R⁻¹)*gramEigenvalues (twoFormLower w) i:=by
      calc
        _=c^2*(Real.sqrt (gramEigenvalues (twoFormLower w) i/R))^2:=by ring
        _=_:=by rw [Real.sq_sqrt hsq]; ring
    rw [he,Complex.ofReal_mul,mul_assoc]
  · rw [←hh,mul_zero,mul_zero,mul_zero]
end
end YangEvenCuts
