import YangEvenCuts.SubsetComplexPairEstimate
import YangEvenCuts.InverseFrameExponential
import YangEvenCuts.InverseMode
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
variable {n:ℕ}

theorem subset_gradeEmbed_basis {d k:ℕ} (I:DetIndex d k):gradeEmbed (detBasis I)=fockDelta I.val:=by
  ext S
  rw [gradeEmbed_at,fockDelta_apply]
  by_cases h:S.card=k
  · rw [dif_pos h]
    by_cases he:S=I.val
    · subst S; simp [detBasis]
    · have hh: (⟨S,h⟩:DetIndex d k)≠I:=fun H=>he (congrArg Subtype.val H)
      simp [detBasis,hh,he]
  · rw [dif_neg h,ite_eq_right (fun H=>h ((congrArg Finset.card H).trans I.property))]

theorem subset_twoForm_creation (w:Form (2*n) 2) (x:PlaneFock n):
    (star (twoFormLower w)) x=wedgeFock (gradeEmbed w) x:=by
  conv_lhs => rw [fockDelta_expansion x]
  conv_rhs => rw [fockDelta_expansion x]
  rw [map_sum,wedgeFock_sum_right]
  apply Finset.sum_congr rfl
  intro S hS
  rw [map_smul,wedgeFock_smul_right,←subset_gradeEmbed_basis (⟨S,rfl⟩:DetIndex (2*n) S.card),
    twoForm_creation_grade,wedgeFock_grade]

theorem subset_frame_creation (e:Frame (2*n)) (w:Form (2*n) 2) (x:PlaneFock n):
    frameExteriorMap e (star (twoFormLower w) x)=
      star (twoFormLower (frameExteriorForm e w)) (frameExteriorMap e x):=by
  rw [subset_twoForm_creation,subset_twoForm_creation,frameExteriorMap_wedge,frameExteriorForm_embed]

theorem subset_frame_lower (e:Frame (2*n)) (w:Form (2*n) 2) (x:PlaneFock n):
    frameExteriorMap e (twoFormLower w x)=
      twoFormLower (frameExteriorForm e w) (frameExteriorMap e x):=by
  apply ext_inner_left ℂ
  intro y
  obtain ⟨z,rfl⟩:∃ z,frameExteriorMap e z=y:=⟨frameExteriorMap (inverseModeFrame e) y,inverseModeFrame_inverse e y⟩
  rw [frameExteriorMap_inner,←LinearMap.adjoint_inner_left,←LinearMap.star_eq_adjoint,
    ←LinearMap.adjoint_inner_left (twoFormLower (frameExteriorForm e w)),←LinearMap.star_eq_adjoint,
    ←subset_frame_creation,frameExteriorMap_inner]

theorem subset_frame_Q (e:Frame (2*n)) (t:Fin n→ℝ) (j:ℕ):
    gradeEmbed (Q (frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i)))) j)=
      frameExteriorMap e (subsetQ t j):=by
  unfold subsetQ Q normForm
  have hn:normSq (twoPower (frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i)))) j)=
      normSq (twoPower (inversePairForm (fun i=>Real.sqrt (t i))) j):=by
    rw [←gradeEmbed_norm, inverseFrame_twoPower_embed,frameExteriorMap_norm,gradeEmbed_norm]
  rw [hn]
  change gradeEmbed ((((Real.sqrt (normSq (twoPower (inversePairForm (fun i=>Real.sqrt (t i))) j)))⁻¹:ℝ):ℂ) •
    twoPower (frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i)))) j)=
    frameExteriorMap e (gradeEmbed ((((Real.sqrt (normSq (twoPower (inversePairForm (fun i=>Real.sqrt (t i))) j)))⁻¹:ℝ):ℂ) •
      twoPower (inversePairForm (fun i=>Real.sqrt (t i))) j))
  rw [gradeEmbed_smul,gradeEmbed_smul,inverseFrame_twoPower_embed,map_smul]

end YangEvenCuts
