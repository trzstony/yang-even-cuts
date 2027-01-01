import YangEvenCuts.FrameExteriorSign

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n:ℕ}

noncomputable def frameExteriorMap (e:Frame (2*n)) : EndOp (PlaneFock n) where
  toFun x:=∑ S:Finset (Fin (2*n)),x S • frameWord e S.sort
  map_add' x y:=by
    simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x:=by
    simp only [PiLp.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum,RingHom.id_apply]

theorem frameExteriorMap_apply (e:Frame (2*n)) (x:PlaneFock n) :
    frameExteriorMap e x=∑ S:Finset (Fin (2*n)),x S • frameWord e S.sort := rfl

private theorem sum_basis_single {ι E:Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid E] [Module ℂ E] (u:ι→E) (i:ι) :
    (∑ j:ι,(if j=i then (1:ℂ) else 0) • u j)=u i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · simp

theorem frameExteriorMap_delta (e:Frame (2*n)) (S:Finset (Fin (2*n))) :
    frameExteriorMap e (fockDelta S)=frameWord e S.sort := by
  classical
  rw [frameExteriorMap_apply]
  simp only [fockDelta_apply]
  have hh := sum_basis_single (ι:=Finset (Fin (2*n))) (E:=PlaneFock n) (fun T=>frameWord e T.sort) S
  exact hh

theorem fockDelta_expansion {d:ℕ} (x:Reused.Fk (Fin d)) :
    x=∑ S:Finset (Fin d),x S • fockDelta S := by
  classical
  ext T
  rw [WithLp.ofLp_sum,Finset.sum_apply,Finset.sum_eq_single T]
  · simp [PiLp.smul_apply,fockDelta_apply]
  · intro S _ h
    simp [PiLp.smul_apply,fockDelta_apply,Ne.symm h]
  · simp

private theorem orthonormal_sum_inner {ι E:Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u:ι→E)
    (hu:∀ i j,Inner.inner ℂ (u i) (u j)=if i=j then 1 else 0) (c d:ι→ℂ) :
    Inner.inner ℂ (∑ i,c i • u i) (∑ i,d i • u i)=∑ i,star (c i)*d i := by
  rw [sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,hu]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ h; simp [Ne.symm h]
  · simp

theorem frameExteriorMap_inner (e:Frame (2*n)) (x y:PlaneFock n) :
    Inner.inner ℂ (frameExteriorMap e x) (frameExteriorMap e y)=Inner.inner ℂ x y := by
  classical
  rw [frameExteriorMap_apply,frameExteriorMap_apply]
  rw [sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,frameWord_sorted_inner]
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_eq_single S]
  · simp [RCLike.inner_apply,mul_comm]
  · intro T _ h
    simp [Ne.symm h]
  · simp


theorem frameExteriorMap_norm (e:Frame (2*n)) (x:PlaneFock n) :
    ‖frameExteriorMap e x‖=‖x‖ := by
  have h:=congrArg Complex.re (frameExteriorMap_inner e x x)
  have hx := inner_self_eq_norm_sq (𝕜:=ℂ) x
  have hy := inner_self_eq_norm_sq (𝕜:=ℂ) (frameExteriorMap e x)
  change (Inner.inner ℂ x x).re=‖x‖^2 at hx
  change (Inner.inner ℂ (frameExteriorMap e x) (frameExteriorMap e x)).re=‖frameExteriorMap e x‖^2 at hy
  rw [hx,hy] at h
  exact le_antisymm (le_of_sq_le_sq h.le (norm_nonneg _)) (le_of_sq_le_sq h.ge (norm_nonneg _))

theorem frameExteriorMap_vacuum (e:Frame (2*n)) :
    frameExteriorMap e (fockDelta ∅)=fockDelta ∅:=by rw [frameExteriorMap_delta,Finset.sort_empty,frameWord]

theorem frameExteriorMap_cre_delta (e:Frame (2*n)) (i:Fin (2*n)) (S:Finset (Fin (2*n))) :
    frameExteriorMap e (Reused.cre i (fockDelta S))=star (frameAnn e i) (frameExteriorMap e (fockDelta S)) := by
  rw [fockDelta_cre,frameExteriorMap_delta,frameWord_sorted_insert]
  split_ifs
  · exact map_zero _
  · rw [map_smul,frameExteriorMap_delta]

theorem frameExteriorMap_cre (e:Frame (2*n)) (i:Fin (2*n)) (x:PlaneFock n) :
    frameExteriorMap e (Reused.cre i x)=star (frameAnn e i) (frameExteriorMap e x) := by
  conv_lhs => rw [fockDelta_expansion x]
  conv_rhs => rw [fockDelta_expansion x]
  simp only [map_sum,map_smul,frameExteriorMap_cre_delta]

theorem frameExteriorMap_word (e:Frame (2*n)) (L:List (Fin (2*n))) :
    frameExteriorMap e (physicalExteriorWord L)=frameWord e L := by
  induction L with
  | nil=>exact frameExteriorMap_vacuum e
  | cons i L ih=>rw [physicalExteriorWord_cons,frameExteriorMap_cre,ih,frameWord]

end
end YangEvenCuts
