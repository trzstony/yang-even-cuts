import YangEvenCuts.SubsetBestEventual
import YangEvenCuts.InversePairDerivative
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
variable {n:ℕ}

noncomputable def subsetPowerF (v:Form (2*n) 2) (j:ℕ):PlaneFock n:=gradeEmbed (twoPower v j)

theorem subsetPowerF_zero (v:Form (2*n) 2):subsetPowerF v 0=fockDelta ∅:=by
  ext S
  unfold subsetPowerF
  rw [gradeEmbed_at,fockDelta_apply]
  by_cases h:S.card=0
  · rw [dif_pos h,ite_eq_left (Finset.card_eq_zero.mp h)]
    rfl
  · rw [dif_neg h,ite_eq_right (fun H=>h (by rw [H]; rfl))]

theorem subsetPowerF_succ (v:Form (2*n) 2) (j:ℕ):
    subsetPowerF v (j+1)=wedgeFock (subsetPowerF v j) (gradeEmbed v):=by
  unfold subsetPowerF
  rw [twoPower,gradeEmbed_regrade,wedgeFock_grade]

theorem subsetPowerF_smul (v:Form (2*n) 2) (a:ℂ) (j:ℕ):
    subsetPowerF (a • v) j=a^j • subsetPowerF v j:=by
  induction j with
  | zero=>rw [subsetPowerF_zero,subsetPowerF_zero,pow_zero,one_smul]
  | succ j ih=>rw [subsetPowerF_succ,ih,gradeEmbed_smul,wedgeFock_smul_left,wedgeFock_smul_right,smul_smul,pow_succ,subsetPowerF_succ]

noncomputable def subsetWedgeReal (v:Form (2*n) 2):PlaneFock n→L[ℝ] PlaneFock n:=
  (LinearMap.toContinuousLinearMap (wedgeFockLeft (gradeEmbed v))).restrictScalars ℝ

theorem subsetWedgeReal_apply (v:Form (2*n) 2) (x:PlaneFock n):
    subsetWedgeReal v x=wedgeFock x (gradeEmbed v):=rfl

theorem subsetWedgeReal_affine (v u:Form (2*n) 2) (θ:ℝ):
    subsetWedgeReal (v+(θ:ℂ) • u)=subsetWedgeReal v+θ • subsetWedgeReal u:=by
  apply ContinuousLinearMap.ext
  intro x
  change wedgeFock x (gradeEmbed (v+(θ:ℂ) • u))=wedgeFock x (gradeEmbed v)+θ • wedgeFock x (gradeEmbed u)
  rw [gradeEmbed_add,gradeEmbed_smul]
  rw [show wedgeFock x (gradeEmbed v+(θ:ℂ) • gradeEmbed u)=wedgeFock x (gradeEmbed v)+wedgeFock x ((θ:ℂ) • gradeEmbed u) from (wedgeFockRight x).map_add _ _]
  rw [wedgeFock_smul_right]
  rfl

theorem subsetWedgeReal_comm (v u:Form (2*n) 2) (x:PlaneFock n):
    subsetWedgeReal v (subsetWedgeReal u x)=subsetWedgeReal u (subsetWedgeReal v x):=by
  simp only [subsetWedgeReal_apply,wedgeFock_assoc]
  rw [wedgeFock_even_comm_all (gradeEmbed u) (gradeEmbed v) (gradeEmbed_even u (by decide))]

theorem subsetPowerF_derivative (v u:Form (2*n) 2) (j:ℕ):
    HasDerivAt (fun θ:ℝ=>subsetPowerF (v+(θ:ℂ) • u) (j+1))
      ((j+1:ℝ) • subsetWedgeReal u (subsetPowerF v j)) 0:=by
  have hA:HasDerivAt (fun θ:ℝ=>subsetWedgeReal v+θ • subsetWedgeReal u) (subsetWedgeReal u) 0:=by
    have H:HasDerivAt (fun θ:ℝ=>subsetWedgeReal v+θ • subsetWedgeReal u) (0+(1:ℝ) • subsetWedgeReal u) 0:=
      (hasDerivAt_const (0:ℝ) (subsetWedgeReal v)).add ((hasDerivAt_id (0:ℝ)).smul_const (subsetWedgeReal u))
    simpa only [zero_add,one_smul] using H
  have hfun (k:ℕ):(fun θ:ℝ=>subsetPowerF (v+(θ:ℂ) • u) (k+1))=
    fun θ:ℝ=>(subsetWedgeReal v+θ • subsetWedgeReal u) (subsetPowerF (v+(θ:ℂ) • u) k):=by
    funext θ
    rw [←subsetWedgeReal_affine,subsetWedgeReal_apply,subsetPowerF_succ]
  induction j with
  | zero=>
    rw [hfun 0]
    have h0:HasDerivAt (fun θ:ℝ=>subsetPowerF (v+(θ:ℂ) • u) 0) 0 0:=by
      simp only [subsetPowerF_zero]
      exact hasDerivAt_const _ _
    have h:=hA.clm_apply h0
    simpa only [Nat.cast_zero,zero_add,one_smul,subsetPowerF_zero,map_zero,add_zero] using h
  | succ j ih=>
    rw [hfun (j+1)]
    have h:=hA.clm_apply ih
    simp only [Complex.ofReal_zero,zero_smul,add_zero,ContinuousLinearMap.map_smul,subsetWedgeReal_comm] at h
    have hp:subsetWedgeReal v (subsetPowerF v j)=subsetPowerF v (j+1):=by rw [subsetWedgeReal_apply,subsetPowerF_succ]
    have hAv:(subsetWedgeReal v+(0:ℝ) • subsetWedgeReal u)=subsetWedgeReal v:=by
      apply ContinuousLinearMap.ext
      intro x
      change subsetWedgeReal v x+(0:ℝ) • subsetWedgeReal u x=subsetWedgeReal v x
      rw [zero_smul,add_zero]
    rw [hAv,subsetWedgeReal_comm,hp] at h
    have he:((j+1:ℕ):ℝ)+1=1+((j:ℝ)+1):=by push_cast; ring
    rw [he,add_smul,one_smul]
    exact h

end YangEvenCuts
