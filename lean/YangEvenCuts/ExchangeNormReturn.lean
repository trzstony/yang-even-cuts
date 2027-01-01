import YangEvenCuts.ExchangeReindex

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]

noncomputable def returnThreeTerm (w:ι→ℝ) (f:Reused.Fk ι) (S T M:Finset ι) : ℂ :=
  exchangeMaskWeight w S T Finset.univ M*f S*f (switchSet S T M)*
    f (switchSet T S M)*f T

theorem returnFourTerm_sum_double (w:ι→ℝ) (f:Reused.Fk ι) (S T M:Finset ι) :
    (∑ D:Finset ι,if returnLabelsOK (S,T,M,D) then returnFourTerm w f (S,T,M,D) else 0)=
      returnThreeTerm w f S T M := by
  by_cases hm:M⊆singleSet S T
  · have he:(∑ D:Finset ι,if returnLabelsOK (S,T,M,D) then returnFourTerm w f (S,T,M,D) else 0)=
        ∑ D∈(S∩T).powerset,returnFourTerm w f (S,T,M,D) := by
      rw [show (S∩T).powerset=Finset.univ.filter (fun D:Finset ι=>D⊆S∩T) by ext D; simp,Finset.sum_filter]
      simp only [returnLabelsOK,hm,true_and]
    rw [he]
    calc
      _ = returnThreeTerm w f S T M * ∑ D∈(S∩T).powerset,doubleMaskWeight w D (S∩T) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro D hD
        unfold returnFourTerm returnThreeTerm
        simp only [Prod.fst,Prod.snd]
        ring
      _ = _ := by rw [doubleMaskWeight_sum,mul_one]
  · simp [returnLabelsOK,hm,returnThreeTerm,exchangeMaskWeight_zero w S T M hm]

theorem returnThreeTerm_sum (w:ι→ℝ) (f:Reused.Fk ι) (S T:Finset ι) :
    (∑ M:Finset ι,returnThreeTerm w f S T M)=
      f S*f T*exchangeRotationWeighted w Finset.univ (tensorVec f f) (S,T) := by
  rw [exchangeRotationWeighted_expand,show (Finset.univ:Finset ι).powerset=Finset.univ by ext M; simp,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro M hM
  unfold returnThreeTerm
  change _ = _ * (_ * (f (switchSet S T M)*f (switchSet T S M)))
  ring

/-- Exact rotation-return identity for the real homogeneous inputs in
the manuscript, without an assumed overlap identity. -/
theorem exchangeContractionVec_norm_eq_inner {d:ℕ} (w:Fin d→ℝ) (f:Reused.Fk (Fin d)) (p:ℕ)
    (hf:∀ S,star (f S)=f S) (hg:∀ S,S.card≠p→f S=0) :
    ((‖exchangeContractionVec w f‖^2:ℝ):ℂ)=
      ⟪tensorVec f f,exchangeRotationWeighted w Finset.univ (tensorVec f f)⟫_ℂ := by
  rw [exchangeContractionVec_norm_reindexed w f p hf hg]
  simp only [Fintype.sum_prod_type,returnFourTerm_sum_double,returnThreeTerm_sum]
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  change _ = _ * star (f S*f T)
  rw [star_mul,hf,hf]
  ring

theorem exchangeContractionVec_rotate {d:ℕ} (w:Fin d→ℝ) (f:Reused.Fk (Fin d)) (p:ℕ)
    (hf:∀ S,star (f S)=f S) (hg:∀ S,S.card≠p→f S=0) :
    ‖exchangeContractionVec w f‖^2≤‖f‖^4 := by
  have h := norm_inner_le_norm (𝕜:=ℂ) (tensorVec f f) (exchangeRotationWeighted w Finset.univ (tensorVec f f))
  rw [← exchangeContractionVec_norm_eq_inner w f p hf hg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    exchangeRotationWeighted_norm,← sq,tensorVec_norm_sq] at h
  simpa only [← pow_add] using h

end
end YangEvenCuts
