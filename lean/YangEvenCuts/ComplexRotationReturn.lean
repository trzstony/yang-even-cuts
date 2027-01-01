import YangEvenCuts.ExchangeNormReturn

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]

noncomputable def conjFock (f:Reused.Fk ι) : Reused.Fk ι :=
  WithLp.toLp 2 (fun S=>star (f S))

noncomputable def complexContractionTerm (w:ι→ℝ) (f:Reused.Fk ι) (K I J:Finset ι) : ℂ :=
  if Disjoint K I ∧ Disjoint K J then
    fockWeight (exchangeA w) K*removalPairSign K I J*f (K∪I)*star (f (K∪J)) else 0

noncomputable def complexContractionVec (w:ι→ℝ) (f:Reused.Fk ι) : CopyFock ι :=
  IsNilpotent.exp (copyContraction w)
    (tensorVec (fockD (exchangeRootB w) f) (fockD (exchangeRootB w) (conjFock f)))

theorem complexContractionVec_coeff (w:ι→ℝ) (f:Reused.Fk ι) (I J:Finset ι) :
    complexContractionVec w f (I,J)=
      fockWeight (exchangeRootB w) I*fockWeight (exchangeRootB w) J*
      ∑ K:Finset ι,complexContractionTerm w f K I J := by
  unfold complexContractionVec
  rw [copyContraction_weighted_exp_apply]
  have he : (fun i=>w i*(exchangeRootB w i)^2)=exchangeA w := by
    funext i
    rw [exchangeRootB_sq]
    rfl
  rw [he]
  rfl

noncomputable def complexRemovalFourTerm (w:ι→ℝ) (f:Reused.Fk ι) (q:FourSets ι) : ℂ :=
  (fockWeight (exchangeA w) q.1*fockWeight (exchangeA w) q.2.1*
    fockWeight (exchangeB w) q.2.2.1*fockWeight (exchangeB w) q.2.2.2)*
    (removalPairSign q.1 q.2.2.1 q.2.2.2*removalPairSign q.2.1 q.2.2.1 q.2.2.2)*
    star (f (q.1∪q.2.2.1))*f (q.1∪q.2.2.2)*f (q.2.1∪q.2.2.1)*star (f (q.2.1∪q.2.2.2))

theorem complexContractionVec_norm_expanded (w:ι→ℝ) (f:Reused.Fk ι) :
    ((‖complexContractionVec w f‖^2:ℝ):ℂ)=
      ∑ I:Finset ι,∑ J:Finset ι,∑ K:Finset ι,∑ L:Finset ι,
        if removalLabelsOK (K,L,I,J) then complexRemovalFourTerm w f (K,L,I,J) else 0 := by
  rw [EuclideanSpace.norm_sq_eq,Complex.ofReal_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.sum_congr rfl
  intro J hJ
  rw [Complex.ofReal_pow,← Complex.conj_mul',← Complex.star_def,complexContractionVec_coeff]
  simp only [star_mul,star_sum,fockWeight_real]
  have hweight : fockWeight (exchangeRootB w) I * fockWeight (exchangeRootB w) J *
      (fockWeight (exchangeRootB w) I * fockWeight (exchangeRootB w) J) =
      fockWeight (exchangeB w) I * fockWeight (exchangeB w) J := by
    rw [← fockWeight_rootB_sq,← fockWeight_rootB_sq]
    ring
  rw [show (∑ K, star (complexContractionTerm w f K I J)) *
      (fockWeight (exchangeRootB w) J * fockWeight (exchangeRootB w) I) *
      (fockWeight (exchangeRootB w) I * fockWeight (exchangeRootB w) J *
      ∑ K, complexContractionTerm w f K I J) =
      (fockWeight (exchangeRootB w) I * fockWeight (exchangeRootB w) J *
      (fockWeight (exchangeRootB w) I * fockWeight (exchangeRootB w) J)) *
      ((∑ K, star (complexContractionTerm w f K I J)) *
      ∑ K, complexContractionTerm w f K I J) by ring, hweight]
  rw [Finset.sum_mul,Finset.mul_sum]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro K hK
  apply Finset.sum_congr rfl
  intro L hL
  unfold complexContractionTerm complexRemovalFourTerm removalLabelsOK
  by_cases h₁:Disjoint K I ∧ Disjoint K J <;> by_cases h₂:Disjoint L I ∧ Disjoint L J
  · simp [h₁,h₂,h₁.1,h₁.2,h₂.1,h₂.2,star_mul,fockWeight_real,removalPairSign_real]; ring
  · simp [h₁,h₂,show ¬(Disjoint K I ∧ Disjoint K J ∧ Disjoint L I ∧ Disjoint L J) from fun h=>h₂ ⟨h.2.2.1,h.2.2.2⟩]
  · simp [h₁,h₂,show ¬(Disjoint K I ∧ Disjoint K J ∧ Disjoint L I ∧ Disjoint L J) from fun h=>h₁ ⟨h.1,h.2.1⟩]
  · simp [h₁,h₂,show ¬(Disjoint K I ∧ Disjoint K J ∧ Disjoint L I ∧ Disjoint L J) from fun h=>h₁ ⟨h.1,h.2.1⟩]
noncomputable def complexReturnFourTerm (w:ι→ℝ) (f:Reused.Fk ι) (q:FourSets ι) : ℂ :=
  exchangeMaskWeight w q.1 q.2.1 Finset.univ q.2.2.1*
    doubleMaskWeight w q.2.2.2 (q.1∩q.2.1)*
    star (f q.1)*f (switchSet q.1 q.2.1 q.2.2.1)*
    f (switchSet q.2.1 q.1 q.2.2.1)*star (f q.2.1)

theorem complexRemovalFourTerm_eq_return {d:ℕ} (w:Fin d→ℝ) (f:Reused.Fk (Fin d)) (p:ℕ)
    (hf:∀ S,S.card≠p→f S=0) (q:FourSets (Fin d)) (h:removalLabelsOK q) :
    complexRemovalFourTerm w f q=complexReturnFourTerm w f (removalToReturn q) := by
  obtain ⟨K,L,I,J⟩:=q
  obtain ⟨h₁,h₂⟩:=removalToReturn_swapped K L I J h
  unfold complexRemovalFourTerm complexReturnFourTerm removalToReturn
  simp only [Prod.fst,Prod.snd,h₁,h₂]
  by_cases he:I.card=J.card
  · rw [removalLabel_signed_weight_eq w K L I J h he]
  · have hc₁ : (K∪I).card=K.card+I.card:=Finset.card_union_of_disjoint h.1
    have hc₂ : (K∪J).card=K.card+J.card:=Finset.card_union_of_disjoint h.2.1
    by_cases hc:(K∪I).card=p
    · have hzero := hf (K∪J) (by omega)
      simp [hzero]
    · simp [hf _ hc]

theorem complex_sum_removal_to_return {d:ℕ} (w:Fin d→ℝ) (f:Reused.Fk (Fin d)) (p:ℕ)
    (hf:∀ S,S.card≠p→f S=0) :
    (∑ q:FourSets (Fin d),if removalLabelsOK q then complexRemovalFourTerm w f q else 0)=
      ∑ q:FourSets (Fin d),if returnLabelsOK q then complexReturnFourTerm w f q else 0 := by
  rw [← Finset.sum_filter,← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter,← Finset.sum_subtype_eq_sum_filter]
  simp only [Finset.subtype_univ]
  exact Fintype.sum_equiv (exchangeLabelsEquiv (ι:=Fin d))
    (fun q=>complexRemovalFourTerm w f q.val) (fun q=>complexReturnFourTerm w f q.val)
    (fun q=>complexRemovalFourTerm_eq_return w f p hf q.val q.property)

theorem complexContractionVec_norm_reindexed {d:ℕ} (w:Fin d→ℝ) (f:Reused.Fk (Fin d)) (p:ℕ)
    (hg:∀ S,S.card≠p→f S=0) :
    ((‖complexContractionVec w f‖^2:ℝ):ℂ)=
      ∑ q:FourSets (Fin d),if returnLabelsOK q then complexReturnFourTerm w f q else 0 := by
  rw [complexContractionVec_norm_expanded w f,fourSet_sum_rotate]
  calc
    _ = ∑ q:FourSets (Fin d),if removalLabelsOK q then complexRemovalFourTerm w f q else 0 := by
      simp [Fintype.sum_prod_type]
    _ = _ := complex_sum_removal_to_return w f p hg
noncomputable def complexReturnThreeTerm (w:ι→ℝ) (f:Reused.Fk ι) (S T M:Finset ι) : ℂ :=
  exchangeMaskWeight w S T Finset.univ M*star (f S)*f (switchSet S T M)*
    f (switchSet T S M)*star (f T)

theorem complexReturnFourTerm_sum_double (w:ι→ℝ) (f:Reused.Fk ι) (S T M:Finset ι) :
    (∑ D:Finset ι,if returnLabelsOK (S,T,M,D) then complexReturnFourTerm w f (S,T,M,D) else 0)=
      complexReturnThreeTerm w f S T M := by
  by_cases hm:M⊆singleSet S T
  · have he:(∑ D:Finset ι,if returnLabelsOK (S,T,M,D) then complexReturnFourTerm w f (S,T,M,D) else 0)=
        ∑ D∈(S∩T).powerset,complexReturnFourTerm w f (S,T,M,D) := by
      rw [show (S∩T).powerset=Finset.univ.filter (fun D:Finset ι=>D⊆S∩T) by ext D; simp,Finset.sum_filter]
      simp only [returnLabelsOK,hm,true_and]
    rw [he]
    calc
      _ = complexReturnThreeTerm w f S T M * ∑ D∈(S∩T).powerset,doubleMaskWeight w D (S∩T) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro D hD
        unfold complexReturnFourTerm complexReturnThreeTerm
        simp only [Prod.fst,Prod.snd]
        ring
      _ = _ := by rw [doubleMaskWeight_sum,mul_one]
  · simp [returnLabelsOK,hm,complexReturnThreeTerm,exchangeMaskWeight_zero w S T M hm]

theorem complexReturnThreeTerm_sum (w:ι→ℝ) (f:Reused.Fk ι) (S T:Finset ι) :
    (∑ M:Finset ι,complexReturnThreeTerm w f S T M)=
      star (f S)*star (f T)*exchangeRotationWeighted w Finset.univ (tensorVec f f) (S,T) := by
  rw [exchangeRotationWeighted_expand,show (Finset.univ:Finset ι).powerset=Finset.univ by ext M; simp,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro M hM
  unfold complexReturnThreeTerm
  change _ = _ * (_ * (f (switchSet S T M)*f (switchSet T S M)))
  ring

/-- Exact rotation-return identity for the complex homogeneous inputs in
the manuscript, without an assumed overlap identity. -/
theorem complexContractionVec_norm_eq_inner {d:ℕ} (w:Fin d→ℝ) (f:Reused.Fk (Fin d)) (p:ℕ)
    (hg:∀ S,S.card≠p→f S=0) :
    ((‖complexContractionVec w f‖^2:ℝ):ℂ)=
      ⟪tensorVec f f,exchangeRotationWeighted w Finset.univ (tensorVec f f)⟫_ℂ := by
  rw [complexContractionVec_norm_reindexed w f p hg]
  simp only [Fintype.sum_prod_type,complexReturnFourTerm_sum_double,complexReturnThreeTerm_sum]
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  change _ = _ * star (f S*f T)
  rw [star_mul]
  ring

theorem complexContractionVec_rotate {d:ℕ} (w:Fin d→ℝ) (f:Reused.Fk (Fin d)) (p:ℕ)
    (hg:∀ S,S.card≠p→f S=0) :
    ‖complexContractionVec w f‖^2≤‖f‖^4 := by
  have h := norm_inner_le_norm (𝕜:=ℂ) (tensorVec f f) (exchangeRotationWeighted w Finset.univ (tensorVec f f))
  rw [← complexContractionVec_norm_eq_inner w f p hg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    exchangeRotationWeighted_norm,← sq,tensorVec_norm_sq] at h
  simpa only [← pow_add] using h

end
end YangEvenCuts
