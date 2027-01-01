import YangEvenCuts.WickClassPairRMS
import YangEvenCuts.WickTestSymmRMS

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

theorem physicalOneBody_neg (H:Matrix (Fin d) (Fin d) ℂ) :
    physicalOneBody (-H)= -physicalOneBody H := by
  unfold physicalOneBody
  simp only [Matrix.neg_apply,neg_smul,Finset.sum_neg_distrib]

theorem physicalOneBody_star (H:Matrix (Fin d) (Fin d) ℂ) (hH:H.IsHermitian) :
    star (physicalOneBody H)=physicalOneBody H := by
  unfold physicalOneBody
  simp only [star_sum,star_smul,star_mul,Reused.star_ann,
    show ∀ i:Fin d,star (Reused.cre i)=Reused.ann i from fun i=>by rw [←Reused.star_ann,star_star]]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h:=congrFun (congrFun hH j) i
  change star (H i j)=H j i at h
  rw [←h,star_star]

theorem physicalOneBody_symmetric (H:Matrix (Fin d) (Fin d) ℂ) (hH:H.IsHermitian) :
    (physicalOneBody H).IsSymmetric := by
  intro x y
  have h : LinearMap.adjoint (physicalOneBody H)=physicalOneBody H:=by rw [←LinearMap.star_eq_adjoint,physicalOneBody_star H hH]
  calc
    _ = Inner.inner ℂ x ((LinearMap.adjoint (physicalOneBody H)) y) := by
      exact (LinearMap.adjoint_inner_right (physicalOneBody H) x y).symm
    _ = _ := by rw [h]

theorem wickHSsq_neg (H:Matrix (Fin d) (Fin d) ℂ) : wickHSsq (-H)=wickHSsq H := by
  unfold wickHSsq
  simp only [Matrix.neg_apply,norm_neg]

end
section
variable {n:ℕ}

attribute [local irreducible] physicalOneBody centeredSymmTest

theorem wickClass_oneBody_rms (q J m j:ℕ) (hq:1≤q) (b α S μ:ℝ) (hα:0<α) (w₀:Form (2*n) 2)
    (ξ:PlaneFock n) (hξ:WickTestClass q J m j (wickPhysicalTests b α S μ w₀) ξ)
    (H:Matrix (Fin (2*n)) (Fin (2*n)) ℂ) (hH:H.IsHermitian) (hHn:wickHSsq H=1) :
    ‖physicalOneBody H ξ-((b*(Matrix.trace H).re:ℝ):ℂ) • ξ‖≤4*(q:ℝ)^(1/14:ℝ)/α := by
  let A:=physicalOneBody H
  let c:=b*(Matrix.trace H).re
  let L:ℝ:=(q:ℝ)^(1/14:ℝ)
  have hL:1≤L:=Real.one_le_rpow (by exact_mod_cast hq) (by norm_num)
  have hp:wickHTest H α c∈wickPhysicalTests b α S μ w₀:=Or.inl ⟨H,hH,hHn,rfl⟩
  have hn:wickHTest (-H) α (-c)∈wickPhysicalTests b α S μ w₀:=by
    refine Or.inl ⟨-H,hH.neg,by rw [wickHSsq_neg,hHn],?_⟩
    have he:b*(Matrix.trace (-H)).re= -c:=by simp [c,Matrix.trace_neg,Complex.neg_re,mul_neg]
    rw [he]
  have h₁:‖wickHTest H α c ξ‖≤Real.exp L:=(hξ.2.2.2 _ hp).trans (Real.exp_le_exp.mpr wickClassLevel_le)
  have h₂:‖wickHTest (-H) α (-c) ξ‖≤Real.exp L:=(hξ.2.2.2 _ hn).trans (Real.exp_le_exp.mpr wickClassLevel_le)
  have he:wickHTest H α c=centeredSymmTest A α c:=by unfold wickHTest centeredSymmTest A wickCLM; rfl
  have hf:wickHTest (-H) α (-c)=centeredSymmTest A (-α) c:=by
    have hCLM:wickCLM (physicalOneBody (-H))= -A.toContinuousLinearMap:=by
      ext x
      rw [wickCLM_apply,physicalOneBody_neg,LinearMap.neg_apply,ContinuousLinearMap.neg_apply]
      rfl
    have harg:((α:ℂ) • wickCLM (physicalOneBody (-H)):WickCLM (2*n))=
        ((-α:ℝ):ℂ) • A.toContinuousLinearMap:=by
      rw [hCLM,smul_neg,←neg_smul,Complex.ofReal_neg]
    unfold wickHTest centeredSymmTest
    rw [harg,show -α*(-c)=α*c by ring,show -(-α)*c=α*c by ring]
  rw [he] at h₁
  rw [hf] at h₂
  exact centeredSymmTest_rms A (physicalOneBody_symmetric H hH) ξ hξ.1 α L c hα hL h₁ h₂

end
end YangEvenCuts
