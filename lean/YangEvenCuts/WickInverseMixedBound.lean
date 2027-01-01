import YangEvenCuts.WickInverseMixedIndex
import YangEvenCuts.WickOddInverse
import YangEvenCuts.WickPrecedingProduct

namespace YangEvenCuts
open scoped BigOperators
section
variable {d a c J:ℕ}
attribute [local irreducible] wickFock gradeEmbed

theorem wickInverse_mixed_bound (b B:ℝ) (hb:0≤b) (hb':b≤1) (hB:0<B) (hJ:1≤J)
    (ha:a≤2*J) (hc:c≤2*J) (ξ:Reused.Fk (Fin d))
    (v:Form (d+d) a) (u:Form (d+d) c)
    (hprod:∀ k≤a,∀ l≤c,∀ x:Form (d+d) k,∀ y:Form (d+d) l,
      ‖(wickFock b (gradeEmbed x)*wickFock b (gradeEmbed y)) ξ‖≤
        wickT B J k*wickT B J l*‖gradeEmbed x‖*‖gradeEmbed y‖) :
    ‖(wickFock b (wedgeFock (gradeEmbed v) (gradeEmbed u))-
      wickFock b (gradeEmbed v)*wickFock b (gradeEmbed u)) ξ‖≤
    (∑ h∈Finset.Icc 1 (min a c),(2*(J:ℝ))^h*wickT B J (a-h)*wickT B J (c-h))*‖gradeEmbed v‖*‖gradeEmbed u‖ := by
  have hsum:=wickInverse_nonempty b v (gradeEmbed u)
  have he:wickFock b (wedgeFock (gradeEmbed v) (gradeEmbed u))-
      wickFock b (gradeEmbed v)*wickFock b (gradeEmbed u)=
      ∑ K∈Finset.univ.erase (∅:Finset (WickLabel d)),wickInverseTerm b a (gradeEmbed v) (gradeEmbed u) K:=by
    rw [hsum,add_sub_cancel_left]
    rfl
  rw [he,wickInverseTerm_group_mixed,LinearMap.sum_apply]
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro h hh
  have hm:=Finset.mem_Icc.mp hh
  have hha:h≤a:=hm.2.trans (min_le_left _ _)
  have hhc:h≤c:=hm.2.trans (min_le_right _ _)
  rw [LinearMap.sum_apply]
  apply (norm_sum_le _ _).trans
  have hcost:=wickLossCost_cap (-1) (by norm_num) b hb hb' v u ha hc (h:=h)
  calc
    _ ≤ ∑ I:DetIndex (d+d) h,(wickT B J (a-h)*wickT B J (c-h))*
        (‖wickClosedWeight (-1) b a I.val‖*‖wickLeftResidual I.val (gradeEmbed v)‖*‖wickRightResidual I.val (gradeEmbed u)‖):=by
      apply Finset.sum_le_sum
      intro I _
      have hIa:I.val.card≤a:=by rw [I.property]; exact hha
      have hIc:I.val.card≤c:=by rw [I.property]; exact hhc
      obtain ⟨x,hx⟩:=wickOrderedAnn_grade I.val v hIa
      obtain ⟨y,hy⟩:=wickPartner_grade I.val u hIc
      have hx':wickLeftResidual I.val (gradeEmbed v)=gradeEmbed x:=hx
      have hy':wickRightResidual I.val (gradeEmbed u)=gradeEmbed y:=hy
      unfold wickInverseTerm
      rw [LinearMap.smul_apply,norm_smul,hx',hy']
      have hh:=hprod (a-I.val.card) (by omega) (c-I.val.card) (by omega) x y
      have hT1:wickT B J (a-I.val.card)=wickT B J (a-h):=by rw [I.property]
      have hT2:wickT B J (c-I.val.card)=wickT B J (c-h):=by rw [I.property]
      rw [hT1,hT2] at hh
      calc
        _ ≤ ‖wickClosedWeight (-1) b a I.val‖*(wickT B J (a-h)*wickT B J (c-h)*‖gradeEmbed x‖*‖gradeEmbed y‖):=
          mul_le_mul_of_nonneg_left hh (norm_nonneg _)
        _ = _:=by ring
    _ = (wickT B J (a-h)*wickT B J (c-h))*wickLossCost (-1) b a h (gradeEmbed v) (gradeEmbed u):=by
      rw [wickLossCost,Finset.mul_sum]
    _ ≤ (wickT B J (a-h)*wickT B J (c-h))*((2*(J:ℝ))^h*‖gradeEmbed v‖*‖gradeEmbed u‖):=
      mul_le_mul_of_nonneg_left hcost (by positivity [wickT_pos hB hJ (a-h),wickT_pos hB hJ (c-h)])
    _ = _:=by ring

end
end YangEvenCuts
