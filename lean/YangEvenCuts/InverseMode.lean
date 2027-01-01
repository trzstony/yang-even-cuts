import YangEvenCuts.InverseOrbitStationary
import YangEvenCuts.FrameExteriorAction
import YangEvenCuts.FrameExteriorForms
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {n:ℕ}

theorem inverseMode_damp (e:Frame (2*n)) (z:ℝ) (x:PlaneFock n):
    inverseDamp z (frameExteriorMap e x)=frameExteriorMap e (inverseDamp z x):=by
  ext S
  rw [inverseDamp_apply,frameExteriorMap_apply,frameExteriorMap_apply,WithLp.ofLp_sum,Finset.sum_apply,Finset.mul_sum,WithLp.ofLp_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro T hT
  rw [PiLp.smul_apply,PiLp.smul_apply,inverseDamp_apply]
  by_cases h:S.card=T.card
  · rw [h]; ring
  · have hz:=frameWord_grade e (T.sort (·≤·)) S (by rwa [Finset.length_sort]); rw [hz]; simp

theorem inverseMode_word_single (e:Frame (2*n)) (i:Fin (2*n)):
    frameExteriorMap e (fockDelta {i})=gradeEmbed (e.vec i):=by
  rw [frameExteriorMap_delta,Finset.sort_singleton,frameWord,frameWord,frameCre_wedge]
  exact wedgeFock_vacuum_right _

noncomputable def inverseModeVec (e:Frame (2*n)) (i:Fin (2*n)) : Form (2*n) 1 :=
  Classical.choose (frameExteriorForm_surjective e 1 (detBasis (singletonIndex i)))

theorem inverseModeVec_embed (e:Frame (2*n)) (i:Fin (2*n)):
    frameExteriorMap e (gradeEmbed (inverseModeVec e i))=fockDelta {i}:=by
  rw [←frameExteriorForm_embed,show frameExteriorForm e (inverseModeVec e i)=detBasis (singletonIndex i) from Classical.choose_spec (frameExteriorForm_surjective e 1 (detBasis (singletonIndex i))),gradeEmbed_detBasis_one]

noncomputable def inverseModeFrame (e:Frame (2*n)):Frame (2*n) where
  vec:=inverseModeVec e
  orthonormal i j:=by
    rw [←gradeEmbed_inner,←frameExteriorMap_inner e, inverseModeVec_embed,inverseModeVec_embed,←gradeEmbed_detBasis_one,←gradeEmbed_detBasis_one,gradeEmbed_inner,inner_detBasis]
    simp only [singletonIndex_injective (2*n) |>.eq_iff]

theorem inverseModeFrame_word (e:Frame (2*n)) (L:List (Fin (2*n))):
    frameExteriorMap e (frameWord (inverseModeFrame e) L)=physicalExteriorWord L:=by
  induction L with
  | nil=>exact frameExteriorMap_vacuum e
  | cons i L ih=>
    rw [frameWord,frameCre_wedge,frameExteriorMap_wedge,physicalExteriorWord_cons,ih]
    change wedgeFock (frameExteriorMap e (gradeEmbed (inverseModeVec e i))) (physicalExteriorWord L)=_
    rw [inverseModeVec_embed,←cre_eq_wedgeFock]

theorem inverseModeFrame_inverse (e:Frame (2*n)) (x:PlaneFock n):
    frameExteriorMap e (frameExteriorMap (inverseModeFrame e) x)=x:=by
  rw [frameExteriorMap_apply (inverseModeFrame e) x,map_sum]
  simp only [map_smul,inverseModeFrame_word,physicalExteriorWord_sorted]
  exact (fockDelta_expansion x).symm

end YangEvenCuts
