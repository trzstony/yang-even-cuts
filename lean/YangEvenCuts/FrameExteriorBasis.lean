import YangEvenCuts.FrameExteriorAction
import YangEvenCuts.GenericPairCAR
import YangEvenCuts.PhysicalOrderedAnn

namespace YangEvenCuts
open scoped InnerProductSpace BigOperators
section
variable {n:ℕ}

noncomputable def frameWord (e:Frame (2*n)) : List (Fin (2*n)) → PlaneFock n
  | [] => fockDelta ∅
  | i::L => star (frameAnn e i) (frameWord e L)

theorem frameWord_ann_vacuum (e:Frame (2*n)) (i:Fin (2*n)) :
    frameAnn e i (frameWord e [])=0 := by
  rw [frameWord,frameAnn,LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [LinearMap.smul_apply,fockDelta_ann]
  simp

theorem frameWord_ann_absent (e:Frame (2*n)) (i:Fin (2*n)) (L:List (Fin (2*n)))
    (hi:i∉L) : frameAnn e i (frameWord e L)=0 := by
  induction L with
  | nil => exact frameWord_ann_vacuum e i
  | cons j L ih =>
    have hij:i≠j:=fun he=>hi (by simp [he])
    have hiL:i∉L:=fun h=>hi (by simp [h])
    rw [frameWord,←mul_apply_eq_comp,car_mixed_neg (frameAnn e) (frameAnn_CAR e) i j hij,
      LinearMap.neg_apply,mul_apply_eq_comp,ih hiL,map_zero,neg_zero]

theorem frameCre_anti (e:Frame (2*n)) (i j:Fin (2*n)) :
    star (frameAnn e i)*star (frameAnn e j)= -(star (frameAnn e j)*star (frameAnn e i)) := by
  have h:=congrArg star (car_anti_neg (frameAnn e) (frameAnn_CAR e) j i)
  simpa only [star_mul,star_neg] using h

theorem frameWord_cre_present (e:Frame (2*n)) (i:Fin (2*n)) (L:List (Fin (2*n)))
    (hi:i∈L) : star (frameAnn e i) (frameWord e L)=0 := by
  induction L with
  | nil => simp at hi
  | cons j L ih =>
    by_cases hij:i=j
    · subst j
      have h:=congrArg star (car_sq_zero (frameAnn e) (frameAnn_CAR e) i)
      rw [star_mul,star_zero] at h
      rw [frameWord,←mul_apply_eq_comp,h,LinearMap.zero_apply]
    · have hiL:i∈L:=by simpa [hij] using hi
      rw [frameWord,←mul_apply_eq_comp,frameCre_anti e i j,LinearMap.neg_apply,mul_apply_eq_comp,
        ih hiL,map_zero,neg_zero]

theorem frameWord_norm (e:Frame (2*n)) (L:List (Fin (2*n))) (hL:L.Nodup) :
    ‖frameWord e L‖=1 := by
  induction L with
  | nil =>
    rw [frameWord]
    have h:Inner.inner ℂ (fockDelta (∅:Finset (Fin (2*n)))) (fockDelta ∅)=1:=by rw [fockDelta_inner_left,fockDelta_apply,if_pos rfl]
    have he:=congrArg Complex.re h
    have hr := inner_self_eq_norm_sq (𝕜:=ℂ) (fockDelta (∅:Finset (Fin (2*n))))
    change Complex.re (Inner.inner ℂ (fockDelta (∅:Finset (Fin (2*n)))) (fockDelta ∅))=‖fockDelta (∅:Finset (Fin (2*n)))‖^2 at hr
    rw [hr] at he
    norm_num at he
    rcases he with he|he
    · exact he
    · have hh:=norm_nonneg (fockDelta (∅:Finset (Fin (2*n))))
      linarith
  | cons i L ih =>
    have h:=car_ann_norms (frameAnn e) (frameAnn_CAR e) i (frameWord e L)
    rw [frameWord_ann_absent e i L (List.nodup_cons.mp hL).1,norm_zero,zero_pow (by decide),zero_add,ih (List.nodup_cons.mp hL).2] at h
    rw [frameWord]
    exact le_antisymm (le_of_sq_le_sq (h.le.trans_eq (by norm_num)) (by norm_num))
      (le_of_sq_le_sq h.ge (norm_nonneg _))

theorem frameWord_inner_zero_of_mem_notMem (e:Frame (2*n)) (i:Fin (2*n)) (L R:List (Fin (2*n)))
    (hi:i∈L) (hj:i∉R) : Inner.inner ℂ (frameWord e L) (frameWord e R)=0 := by
  have h:=congrArg (fun A:EndOp (PlaneFock n)=>A (frameWord e L)) ((frameAnn_CAR e).car i i)
  rw [LinearMap.add_apply,mul_apply_eq_comp,mul_apply_eq_comp,frameWord_cre_present e i L hi,
    map_zero,zero_add,if_pos rfl,one_apply_eq_self] at h
  rw [←h,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_left,frameWord_ann_absent e i R hj,inner_zero_right]

end
end YangEvenCuts
