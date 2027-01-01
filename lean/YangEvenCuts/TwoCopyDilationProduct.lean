import YangEvenCuts.TwoCopyLocalCommute

namespace YangEvenCuts
open scoped BigOperators Matrix Kronecker
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]

noncomputable def copyDilation (g:ι→ℝ) (s:Finset ι) : CopyOp ι :=
  s.noncommProd (fun i=>localDilation (copyAnn i) (g i)) (by
    intro i hi j hj hij
    exact localDilation_commute _ _ (copyAnn_comm i j) (copyAnn_cre_comm i j hij)
      (copyCre_ann_comm i j hij) (copyCre_comm i j) _ _)

noncomputable def dilationCoefficient (g:ℝ) (b c:Prop) [Decidable b] [Decidable c] : ℂ :=
  if ¬b ∧ ¬c then (g:ℂ) else if b ∧ c then ((g⁻¹:ℝ):ℂ) else 1

set_option backward.isDefEq.respectTransparency false in
theorem copyDilation_apply (g:ι→ℝ) (s:Finset ι) (x:CopyFock ι) (S T:Finset ι) :
    copyDilation g s x (S,T)=
      (∏ i∈s,dilationCoefficient (g i) (i∈S) (i∈T))*x (S,T) := by
  induction s using Finset.induction_on with
  | empty => simp [copyDilation,one_apply_eq_self]
  | insert i s hi ih =>
    unfold copyDilation
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi,mul_apply_eq_comp,localDilation_action,
      Finset.prod_insert hi]
    change dilationCoefficient (g i) (i∈S) (i∈T)*copyDilation g s x (S,T)=_
    rw [ih]
    ring

theorem dilationCoefficient_factor (g:ℝ) (hg:g≠0) (b c:Prop) [Decidable b] [Decidable c] :
    dilationCoefficient g b c=(g:ℂ)*(if b then ((g⁻¹:ℝ):ℂ) else 1)*
      (if c then ((g⁻¹:ℝ):ℂ) else 1) := by
  have hg' : (g:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hg
  by_cases hb:b <;> by_cases hc:c <;> simp [dilationCoefficient,hb,hc,hg']

theorem copyDilation_univ_coefficient (g:ι→ℝ) (hg:∀ i,g i≠0) (S T:Finset ι) :
    (∏ i:ι,dilationCoefficient (g i) (i∈S) (i∈T)) =
      (∏ i:ι,(g i:ℂ))*fockWeight (fun i=>(g i)⁻¹) S*fockWeight (fun i=>(g i)⁻¹) T := by
  simp_rw [dilationCoefficient_factor _ (hg _),Finset.prod_mul_distrib]
  unfold fockWeight
  rw [← Finset.prod_filter,← Finset.prod_filter]
  simp

theorem copyDilation_univ_apply (g:ι→ℝ) (hg:∀ i,g i≠0) (x:CopyFock ι) (S T:Finset ι) :
    copyDilation g Finset.univ x (S,T)=
      (∏ i:ι,(g i:ℂ))*fockWeight (fun i=>(g i)⁻¹) S*fockWeight (fun i=>(g i)⁻¹) T*x (S,T) := by
  rw [copyDilation_apply,copyDilation_univ_coefficient g hg]

theorem fockD_matrix (b:ι→ℝ) : coordMatrix (fockD b)=Matrix.diagonal (fockWeight b) := by
  simp [coordMatrix,fockD]

/-- Global diagonal factor exactly equals the two-copy weight in the
paper, with no unproved assumptions about coordinates. -/
theorem copyDilation_global (g:ι→ℝ) (hg:∀ i,g i≠0) :
    copyDilation g Finset.univ=(∏ i:ι,(g i:ℂ)) • tensorOp (fockD (fun i=>(g i)⁻¹)) (fockD (fun i=>(g i)⁻¹)) := by
  apply LinearMap.ext
  intro x
  ext p
  obtain ⟨S,T⟩ := p
  rw [copyDilation_univ_apply g hg]
  simp only [LinearMap.smul_apply,PiLp.smul_apply,smul_eq_mul,tensorOp,fockD_matrix,Matrix.diagonal_kronecker_diagonal]
  change _ = (∏ i:ι,(g i:ℂ))*((Matrix.diagonal (fun p:Finset ι×Finset ι =>
    fockWeight (fun i=>(g i)⁻¹) p.1*fockWeight (fun i=>(g i)⁻¹) p.2)*ᵥ WithLp.ofLp x) (S,T))
  rw [Matrix.mulVec_diagonal]
  ring

end
end YangEvenCuts
