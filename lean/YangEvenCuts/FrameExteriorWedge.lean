import YangEvenCuts.FrameExteriorMap
import YangEvenCuts.WedgeFockNorm

namespace YangEvenCuts
open scoped BigOperators
section
variable {n:ℕ}

theorem frameExteriorMap_wedge_word (e:Frame (2*n)) (L:List (Fin (2*n))) (y:PlaneFock n) :
    frameExteriorMap e (wedgeFock (physicalExteriorWord L) y)=
      wedgeFock (frameWord e L) (frameExteriorMap e y) := by
  induction L with
  | nil=>rw [physicalExteriorWord_nil,frameWord,wedgeFock_vacuum_left,wedgeFock_vacuum_left]
  | cons i L ih=>
    rw [physicalExteriorWord_cons,cre_eq_wedgeFock,wedgeFock_assoc,←cre_eq_wedgeFock,frameExteriorMap_cre,ih,
      frameCre_wedge,frameWord,frameCre_wedge,wedgeFock_assoc]

theorem frameExteriorMap_wedge_delta (e:Frame (2*n)) (S:Finset (Fin (2*n))) (y:PlaneFock n) :
    frameExteriorMap e (wedgeFock (fockDelta S) y)=wedgeFock (frameExteriorMap e (fockDelta S)) (frameExteriorMap e y) := by
  rw [frameExteriorMap_delta,←physicalExteriorWord_sorted S]
  have hh:= @frameExteriorMap_wedge_word n e (S.sort (fun a b=>a≤b)) y
  exact hh

theorem frameExteriorMap_wedge (e:Frame (2*n)) (x y:PlaneFock n) :
    frameExteriorMap e (wedgeFock x y)=wedgeFock (frameExteriorMap e x) (frameExteriorMap e y) := by
  conv_lhs => rw [fockDelta_expansion x]
  conv_rhs => rw [fockDelta_expansion x]
  simp only [wedgeFock_sum_left,wedgeFock_smul_left,map_sum,map_smul,frameExteriorMap_wedge_delta]

noncomputable def frameWordForm (e:Frame (2*n)) (L:List (Fin (2*n))) : Form (2*n) L.length :=
  match L with
  | []=>fun _=>1
  | i::L=>regrade (by simp [Nat.add_comm] : 1+L.length=(i::L).length) (wedge (e.vec i) (frameWordForm e L))

theorem frameWordForm_embed (e:Frame (2*n)) (L:List (Fin (2*n))) :
    gradeEmbed (frameWordForm e L)=frameWord e L := by
  induction L with
  | nil=>
    ext S
    rw [frameWord,gradeEmbed_at,fockDelta_apply]
    simp only [List.length_nil]
    by_cases h:S.card=0
    · rw [dif_pos h,if_pos (Finset.card_eq_zero.mp h)]
      rfl
    · rw [dif_neg h,if_neg (fun hh=>h (by simp [hh]))]
  | cons i L ih=>
    rw [frameWordForm,gradeEmbed_regrade,←wedgeFock_grade,ih,frameWord,frameCre_wedge]

theorem frameWord_grade (e:Frame (2*n)) (L:List (Fin (2*n))) (S:Finset (Fin (2*n))) (h:S.card≠L.length) :
    frameWord e L S=0 := by
  rw [←frameWordForm_embed]
  exact gradeEmbed_support _ _ h

theorem frameExteriorMap_grade (e:Frame (2*n)) {k:ℕ} (x:Form (2*n) k) (S:Finset (Fin (2*n))) (h:S.card≠k) :
    frameExteriorMap e (gradeEmbed x) S=0 := by
  classical
  rw [frameExteriorMap_apply]
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro T _
  rw [PiLp.smul_apply]
  by_cases ht:T.card=k
  · have hh:S.card≠(T.sort (fun a b=>a≤b)).length:=by simpa only [Finset.length_sort,ht] using h
    have hz := @frameWord_grade n e (T.sort (fun a b=>a≤b)) S hh
    rw [hz,smul_zero]
  · rw [gradeEmbed_support _ _ ht,zero_smul]

end
end YangEvenCuts
