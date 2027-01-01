import YangEvenCuts.WickBaseScale
import YangEvenCuts.WickOddFirst

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

theorem wickFock_zero_apply (b:ℝ) (v:Form (d+d) 0) :
    wickFock b (gradeEmbed v)=v (emptyDet (d+d)) • 1 := by
  rw [wickFock_grade,wickOnForm,Fintype.sum_unique]
  change v (emptyDet (d+d)) • wickWord b (∅:Finset (WickLabel d)).sort=_
  rw [Finset.sort_empty,wickWord_nil]

theorem wickFock_zero_norm (b:ℝ) (v:Form (d+d) 0) (x:Reused.Fk (Fin d)) :
    ‖wickFock b (gradeEmbed v) x‖=‖gradeEmbed v‖*‖x‖ := by
  rw [wickFock_zero_apply,LinearMap.smul_apply,one_apply_eq_self,norm_smul]
  have hh:=gradeEmbed_norm v
  rw [normSq,Fintype.sum_unique] at hh
  change ‖gradeEmbed v‖^2=‖v (emptyDet (d+d))‖^2 at hh
  have he:‖gradeEmbed v‖=‖v (emptyDet (d+d))‖:=by nlinarith [norm_nonneg (gradeEmbed v),norm_nonneg (v (emptyDet (d+d)))]
  rw [he]

theorem wickFock_one_apply (b:ℝ) (v:Form (d+d) 1) :
    wickFock b (gradeEmbed v)=∑ i:WickLabel d,v (singletonIndex i) • wickLetter d i := by
  rw [wickFock_grade,wickOnForm]
  symm
  apply Fintype.sum_equiv (singletonEquiv (d+d))
  intro i
  change _=v (singletonIndex i) • wickWord b ({i}:Finset _).sort
  rw [Finset.sort_singleton,wickWord_single]

theorem wickLetter_star_car (b:ℝ) (i j:WickLabel d) :
    star (wickLetter d i)*wickLetter d j+wickLetter d j*star (wickLetter d i)=if i=j then 1 else 0 := by
  rw [wickLetter_star,wickLetter_car b (wickPartner d i) j]
  by_cases h:i=j
  · subst j
    rw [if_pos rfl,add_comm,wickD_partner_sum,one_smul]
  · rw [if_neg h,wickD_partner_support b (wickPartner d i) j (by rw [wickPartner_involutive]; exact Ne.symm h),
      wickD_partner_support b j (wickPartner d i) (fun he=>h ((wickPartnerEquiv d).injective he)),add_zero,zero_smul]

attribute [local irreducible] wickLetter wickFock gradeEmbed
set_option maxHeartbeats 600000 in
theorem wickFock_one_car (b:ℝ) (v:Form (d+d) 1) :
    star (wickFock b (gradeEmbed v))*wickFock b (gradeEmbed v)+
      wickFock b (gradeEmbed v)*star (wickFock b (gradeEmbed v))=
      ((normSq v:ℝ):ℂ) • 1 := by
  classical
  rw [wickFock_one_apply,star_sum]
  simp only [star_smul,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun i j:WickLabel d=>
    (v (singletonIndex i)*star (v (singletonIndex j))) • (star (wickLetter d j)*wickLetter d i))]
  simp_rw [mul_comm (v (singletonIndex _)) (star (v (singletonIndex _)))]
  rw [←Finset.sum_add_distrib]
  simp_rw [←Finset.sum_add_distrib,←smul_add,wickLetter_star_car b]
  have hdiag (i:WickLabel d) :
    (∑ j:WickLabel d,(star (v (singletonIndex i))*v (singletonIndex j)) • (if i=j then (1:WickOp d) else 0))=
      (star (v (singletonIndex i))*v (singletonIndex i)) • 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  simp_rw [hdiag]
  have hcoeff (i:WickLabel d):star (v (singletonIndex i))*v (singletonIndex i)=((‖v (singletonIndex i)‖^2:ℝ):ℂ):=by
    rw [Complex.star_def,Complex.conj_mul',Complex.ofReal_pow]
  simp_rw [hcoeff]
  rw [←Finset.sum_smul]
  congr 1
  unfold normSq
  rw [Complex.ofReal_sum]
  symm
  apply Fintype.sum_equiv (singletonEquiv (d+d)).symm
  intro I
  have he:singletonIndex ((singletonEquiv (d+d)).symm I)=I:=(singletonEquiv (d+d)).apply_symm_apply I
  rw [he]

theorem wickFock_one_norm (b:ℝ) (v:Form (d+d) 1) (x:Reused.Fk (Fin d)) :
    ‖wickFock b (gradeEmbed v) x‖≤‖gradeEmbed v‖*‖x‖ := by
  let A:=wickFock b (gradeEmbed v)
  have hc:star A*A+A*star A=((normSq v:ℝ):ℂ) • 1:=wickFock_one_car b v
  have h₁:Inner.inner ℂ (A x) (A x)=Inner.inner ℂ x ((star A*A) x):=by
    rw [mul_apply_eq_comp,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
  have h₂:Inner.inner ℂ (star A x) (star A x)=Inner.inner ℂ x ((A*star A) x):=by
    have hh:=LinearMap.adjoint_inner_right (star A) x (star A x)
    simpa only [←LinearMap.star_eq_adjoint,star_star,mul_apply_eq_comp] using hh.symm
  have h₃:Inner.inner ℂ (A x) (A x)+Inner.inner ℂ (star A x) (star A x)=
      ((normSq v:ℝ):ℂ)*Inner.inner ℂ x x:=by
    rw [h₁,h₂,←inner_add_right,←LinearMap.add_apply,hc,LinearMap.smul_apply,one_apply_eq_self,inner_smul_right]
  have hh:=congrArg Complex.re h₃
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
  have hre (y:Reused.Fk (Fin d)) : (Inner.inner ℂ y y).re=‖y‖^2:=inner_self_eq_norm_sq (𝕜:=ℂ) y
  rw [hre,hre,hre,←gradeEmbed_norm] at hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  nlinarith [sq_nonneg ‖star A x‖]

end
end YangEvenCuts
