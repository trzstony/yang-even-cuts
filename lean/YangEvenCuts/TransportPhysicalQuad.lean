import YangEvenCuts.TransportGradeDomination
import YangEvenCuts.TransportDeficit
import YangEvenCuts.TransportLayerNumeric
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n:ℕ}

theorem transportQuad_one (x:PlaneFock n):transportQuad 1 x=‖x‖^2:=by
  unfold transportQuad; rw [one_apply_eq_self]; exact inner_self_eq_norm_sq (𝕜:=ℂ) _

theorem transportQuad_gram (P:FockOp n) (x:PlaneFock n) :
    transportQuad (star P*P) x=‖P x‖^2 := by
  unfold transportQuad
  rw [mul_apply_eq_comp,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) _

theorem transportQuad_B (w:Form (2*n) 2) (R:ℝ) (hR:0<R) (x:PlaneFock n):
    transportQuad (transportB w R) x=‖twoFormLower w x‖^2/R := by
  have h:=transportQuad_gram (star (transportP w R)) x
  rw [star_star] at h
  unfold transportB
  rw [h]
  rw [show star (transportP w R)=normalizedLower R w by simp [transportP],
    normalizedLower_norm R hR,div_pow,Real.sq_sqrt hR.le]

theorem transportQuad_C (w:Form (2*n) 2) (x:PlaneFock n):
    transportQuad (transportC w) x=‖x‖^2-twoFormOccupation w x := by
  unfold transportC twoFormOccupation
  have h:=transportQuad_gram (star (twoFormLower w)) x
  rw [star_star] at h
  rw [transportQuad_sub,h,transportQuad_gram]
  ring

theorem transportGram_symm (P:FockOp n):(star P*P).IsSymmetric := by
  rw [LinearMap.star_eq_adjoint]
  exact LinearMap.isSymmetric_adjoint_mul_self P

theorem transport_B_symm (w:Form (2*n) 2) (R:ℝ):(transportB w R).IsSymmetric := by
  have h:=transportGram_symm (star (transportP w R))
  simpa only [star_star,transportB] using h

theorem transport_C_symm (w:Form (2*n) 2):(transportC w).IsSymmetric := by
  unfold transportC
  apply transport_sub_symm
  · have h:=transportGram_symm (star (twoFormLower w))
    simpa only [star_star] using h
  · exact transportGram_symm _

theorem transport_one_symm : (1:FockOp n).IsSymmetric := by
  intro x y; simp

theorem transport_grade_gram_fixed {k:ℕ} (P:FockOp n)
    (hP:∀ x:Form (2*n) k,∃ y:Form (2*n) k,(alN P+1) (gradeEmbed x)=gradeEmbed y)
    (x:PlaneFock n) (hx:gradeProject (2*n) k x=x) :
    gradeProject (2*n) k ((star P*P) x)=(star P*P) x := by
  have ht:=congrArg (fun F:FockOp n=>F x) (transport_grade_comm P hP)
  change gradeProject (2*n) k ((alN P+1) x)=(alN P+1) (gradeProject (2*n) k x) at ht
  rw [hx] at ht
  simp only [LinearMap.add_apply,one_apply_eq_self,map_add,hx,add_left_inj] at ht
  exact ht

theorem transport_B_fixed {k:ℕ} (w:Form (2*n) 2) (R:ℝ) (x:PlaneFock n)
    (hx:gradeProject (2*n) k x=x) :
    gradeProject (2*n) k (transportB w R x)=transportB w R x := by
  unfold transportB
  have h:=transport_grade_gram_fixed (star (transportP w R)) (transport_lower_gram_grade w R) x hx
  rwa [star_star] at h

theorem transport_C_fixed {k:ℕ} (w:Form (2*n) 2) (x:PlaneFock n) (hx:gradeProject (2*n) k x=x):
    gradeProject (2*n) k (transportC w x)=transportC w x := by
  have ha:=transport_grade_gram_fixed (transportP w 1) (transport_raise_gram_grade w 1) x hx
  have hb:=transport_B_fixed w 1 x hx
  have hc:=transport_comm_scale w 1 (by norm_num)
  simp at hc
  rw [←hc,LinearMap.sub_apply,map_sub,ha,hb]

end
end YangEvenCuts
