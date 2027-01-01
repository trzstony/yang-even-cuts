import YangEvenCuts.InverseGraphForm
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {n:ℕ}

theorem inverseMode_vacuumCoeff (e:Frame (2*n)) (f:PlaneFock n):
    frameExteriorMap e f ∅=f ∅:=by
  rw [frameExteriorMap_apply,WithLp.ofLp_sum,Finset.sum_apply,Finset.sum_eq_single (∅:Finset (Fin (2*n)))]
  · rw [Finset.sort_empty,frameWord,PiLp.smul_apply,fockDelta_apply,if_pos rfl,smul_eq_mul,mul_one]
  · intro T hT hne
    have H:=frameWord_grade e T.sort ∅ (by rw [Finset.card_empty,Finset.length_sort]; exact (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hne)).symm)
    simp only [PiLp.smul_apply,H,smul_zero]
  · simp

theorem inverseMode_graphForm (e:Frame (2*n)) (f:PlaneFock n):
    inverseGraphForm (frameExteriorMap e f)=frameExteriorForm e (inverseGraphForm f):=by
  funext I
  unfold inverseGraphForm frameExteriorForm
  rw [inverseMode_vacuumCoeff]
  rw [frameExteriorMap_apply,frameExteriorMap_apply,WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_sum,Finset.sum_apply,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro T hT
  rw [PiLp.smul_apply,PiLp.smul_apply,gradeEmbed_at]
  by_cases h:T.card=2
  · rw [dif_pos h]
    simp only [smul_eq_mul]
    exact mul_div_right_comm _ _ _
  · rw [dif_neg h]
    have H:=frameWord_grade e T.sort I.val (by rw [Finset.length_sort,I.property]; exact Ne.symm h)
    rw [H]; simp

end YangEvenCuts
