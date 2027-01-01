import YangEvenCuts.TransportDomination
import YangEvenCuts.TransportGradeShift
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

section
variable {d k:ℕ}
theorem transport_gradeProject_contract (x:Reused.Fk (Fin d)) : ‖gradeProject d k x‖≤‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro S _
  rw [gradeProject_apply]
  split_ifs <;> simp

theorem transport_gradeProject_square (x:Reused.Fk (Fin d)) :
    gradeProject d k (gradeProject d k x)=gradeProject d k x := by
  change gradeProject d k (gradeEmbed (fun S:DetIndex d k => x S.val))=gradeEmbed (fun S:DetIndex d k=>x S.val)
  exact gradeProject_fix _

theorem transport_grade_fixed_exists (x:Reused.Fk (Fin d)) (hx:gradeProject d k x=x) :
    ∃ v:Form d k,gradeEmbed v=x :=
  ⟨fun S=>x S.val,hx⟩
end

section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem transport_domination_projected (Q H D:EndOp E)
    (hQ:Q.IsSymmetric) (hH:H.IsSymmetric) (hD:D.IsSymmetric)
    (hQfix:∀ x,Q (Q x)=Q x) (hQnorm:∀ x,‖Q x‖≤‖x‖)
    (C M:ℝ) (hC:0≤C) (hM:0≤M)
    (hpos:∀ x,Q x=x→0≤transportQuad D x)
    (hcap:∀ x,Q x=x→transportQuad D x≤M*‖x‖^2)
    (hd:∀ x,Q x=x→|transportQuad H x|≤C*transportQuad D x)
    (x:E) (hx:Q x=x) (hHx:Q (H x)=H x):
    ‖H x‖^2≤2*C^2*M*transportQuad D x := by
  let D':EndOp E:=Q*D*Q
  let H':EndOp E:=Q*H*Q
  have symm (F:EndOp E) (hF:F.IsSymmetric):(Q*F*Q).IsSymmetric:=by
    intro u v
    simp only [mul_apply_eq_comp]
    rw [hQ,hF,hQ]
  have quad (F:EndOp E) (v:E):transportQuad (Q*F*Q) v=transportQuad F (Q v):=by
    unfold transportQuad
    simp only [mul_apply_eq_comp]
    rw [←hQ]
  have hp (v:E):0≤transportQuad D' v:=by
    rw [show D'=Q*D*Q from rfl,quad]
    exact hpos _ (hQfix v)
  have hc (v:E):transportQuad D' v≤M*‖v‖^2:=by
    rw [show D'=Q*D*Q from rfl,quad]
    exact (hcap _ (hQfix v)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hQnorm v) 2) hM)
  have hh (v:E):|transportQuad H' v|≤C*transportQuad D' v:=by
    rw [show D'=Q*D*Q from rfl,show H'=Q*H*Q from rfl,quad,quad]
    exact hd _ (hQfix v)
  have ht:=transport_domination H' D' (symm H hH) (symm D hD) C M hC hM hp hc hh x
  have he:H' x=H x:=by
    simp only [H',mul_apply_eq_comp,hx,hHx]
  rw [he,show D'=Q*D*Q from rfl,quad,hx] at ht
  exact ht

theorem transport_real_smul_symm (F:EndOp E) (hF:F.IsSymmetric) (a:ℝ) :
    (((a:ℝ):ℂ) • F).IsSymmetric:=by
  intro x y
  simp only [LinearMap.smul_apply,inner_smul_left,inner_smul_right,Complex.star_def,Complex.conj_ofReal]
  rw [hF]
theorem transport_sub_symm (F G:EndOp E) (hF:F.IsSymmetric) (hG:G.IsSymmetric) :
    (F-G).IsSymmetric:=by
  intro x y
  simp only [LinearMap.sub_apply,inner_sub_left,inner_sub_right]
  rw [hF,hG]
end
end YangEvenCuts
