import YangEvenCuts.WickEulerIdentity
import YangEvenCuts.WickOddClosure

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}
attribute [local irreducible] wickFock gradeEmbed

theorem wickEuler_inner_sum (b:ℝ) (ξ x:Reused.Fk (Fin d)) (v:Reused.Fk (WickLabel d)) :
    Inner.inner ℂ x (wickFock b (wickEulerSum b v) ξ)=
      ∑ t:WickLabel d,Inner.inner ℂ (star (wickEulerR b t) x) (wickFock b (Reused.ann t v) ξ) := by
  rw [wickEuler_identity,LinearMap.sum_apply,inner_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_apply_eq_comp,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_left]

theorem wickEuler_pair_CS (b:ℝ) (ξ x y:Reused.Fk (Fin d)) (v w:Reused.Fk (WickLabel d)) :
    ((Inner.inner ℂ x (wickFock b (wickEulerSum b v) ξ)).re+
      (Inner.inner ℂ y (wickFock b (wickEulerSum b w) ξ)).re)^2≤
      ((∑ t:WickLabel d,‖star (wickEulerR b t) x‖^2)+(∑ t:WickLabel d,‖star (wickEulerR b t) y‖^2))*
      ((∑ t:WickLabel d,‖wickFock b (Reused.ann t v) ξ‖^2)+(∑ t:WickLabel d,‖wickFock b (Reused.ann t w) ξ‖^2)) := by
  let F:WickLabel d ⊕ WickLabel d→Reused.Fk (Fin d):=Sum.elim (fun t=>star (wickEulerR b t) x) (fun t=>star (wickEulerR b t) y)
  let G:WickLabel d ⊕ WickLabel d→Reused.Fk (Fin d):=Sum.elim (fun t=>wickFock b (Reused.ann t v) ξ) (fun t=>wickFock b (Reused.ann t w) ξ)
  have hh:‖∑ t,Inner.inner ℂ (F t) (G t)‖≤∑ t,‖F t‖*‖G t‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun t _=>norm_inner_le_norm _ _))
  have hc:=Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) Finset.univ (fun t=>‖F t‖) (fun t=>‖G t‖)
  have hr:abs (∑ t,Inner.inner ℂ (F t) (G t)).re≤∑ t,‖F t‖*‖G t‖:=
    (Complex.abs_re_le_norm _).trans hh
  have hpow:=pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at hpow
  have hfinal:=hpow.trans hc
  simp only [Fintype.sum_sum_type,F,G,Sum.elim_inl,Sum.elim_inr,Complex.add_re] at hfinal
  rw [wickEuler_inner_sum,wickEuler_inner_sum]
  exact hfinal

theorem wickEuler_sharp_derivatives (b:ℝ) (ξ:Reused.Fk (Fin d)) {a:ℕ}
    (v:Form (d+d) a) (ha:0<a) (he:Even a) :
    (∑ t:WickLabel d,‖wickFock b (Reused.ann t (wickSharp (gradeEmbed v))) ξ‖^2)=
    ∑ t:WickLabel d,‖star (wickFock b (Reused.ann t (gradeEmbed v))) ξ‖^2 := by
  apply Fintype.sum_equiv (wickPartnerEquiv d) _ _
  intro t
  change ‖wickFock b (Reused.ann t (wickSharp (gradeEmbed v))) ξ‖^2=‖star (wickFock b (Reused.ann (wickPartner d t) (gradeEmbed v))) ξ‖^2
  have h:=wickSharp_ann_grade (wickPartner d t) v
  rw [wickPartner_involutive] at h
  rw [h,map_smul,wickSharp_map,LinearMap.smul_apply,norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul]

theorem wickEuler_derivative_pair_bound {q a:ℕ} (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ))
    (b B:ℝ) (hB:(q:ℝ)/4≤B) (hb:0≤b) (hb':b≤1) (ha:a≤2*wickJ q) (ha0:2≤a) (he:Even a)
    (ξ:Reused.Fk (Fin d)) (v:Form (d+d) a)
    (hprev:∀ k<a-1,∀ u:Form (d+d) k,‖wickFock b (gradeEmbed u) ξ‖≤wickT B (wickJ q) k*‖gradeEmbed u‖) :
    (∑ t:WickLabel d,‖wickFock b (Reused.ann t (gradeEmbed v)) ξ‖^2)+
    (∑ t:WickLabel d,‖wickFock b (Reused.ann t (wickSharp (gradeEmbed v))) ξ‖^2)≤
    (∑ t:WickLabel d,∑ s:WickLabel d,‖wickFock b (Reused.ann s (Reused.ann t (gradeEmbed v))) ξ‖^2)+
    (q:ℝ)^(-(2/5:ℝ))*(wickT B (wickJ q) (a-2))^2*(a:ℝ)*‖gradeEmbed v‖^2 := by
  rw [wickEuler_sharp_derivatives b ξ v (by omega) he,←Finset.sum_add_distrib]
  have ho:Odd (a-1):=by obtain ⟨k,hk⟩:=he; exact ⟨k-1,by omega⟩
  calc
    _ ≤ ∑ t:WickLabel d,((∑ s:WickLabel d,‖wickFock b (Reused.ann s (Reused.ann t (gradeEmbed v))) ξ‖^2)+
          (q:ℝ)^(-(2/5:ℝ))*(wickT B (wickJ q) (a-2))^2*‖Reused.ann t (gradeEmbed v)‖^2):=by
      apply Finset.sum_le_sum
      intro t _
      obtain ⟨u,hu⟩:=wickAnn_grade_pred v (by omega) t
      rw [hu]
      have h:=wickOdd_refined hq hlarge b B hB hb hb' (a:=a-1) (by omega) ho ξ u hprev
      rw [show a-1-1=a-2 by omega] at h
      exact h
    _ = _:=by rw [Finset.sum_add_distrib,←Finset.mul_sum,wickAnn_sum_sq v (by omega)]; ring

end
end YangEvenCuts
