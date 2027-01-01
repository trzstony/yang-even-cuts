import YangEvenCuts.RotationGramSymmetry

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

noncomputable def contractionSectorPurity {d p:ℕ} (f:Form d p) (a:ℕ) : ℝ :=
  if ha:a≤p then remainingPurity (regrade (by omega : p=(p-a)+a) f) else 0

theorem complexContractionVec_eq_zero_outside {d p:ℕ} (u:ℝ) (f:Form d p)
    (I J:Finset (Fin d)) (h: I.card≠J.card ∨ p<I.card) :
    complexContractionVec (fun _=>u) (gradeEmbed f) (I,J)=0 := by
  rcases h with hne|hlt
  · unfold complexContractionVec
    exact copyContraction_weighted_bidegree _ _ _ _ p
      (fun S hS=>by simp [gradeEmbed_at,hS])
      (fun S hS=>by simp [conjFock,gradeEmbed_at,hS]) I J hne
  · rw [complexContractionVec_coeff]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro K _
    unfold complexContractionTerm
    by_cases hh:Disjoint K I ∧ Disjoint K J
    · rw [if_pos hh]
      have hc:(K∪I).card≠p:=by rw [Finset.card_union_of_disjoint hh.1]; omega
      simp [gradeEmbed_at,hc]
    · rw [if_neg hh]

theorem complexContractionVec_const_norm {d p:ℕ} (u:ℝ) (f:Form d p) :
    ‖complexContractionVec (fun _=>u) (gradeEmbed f)‖^2 =
      ∑ a ∈ Finset.range (p+1),
        (u/dilationG u)^(2*(p-a))*((dilationG u)⁻¹)^(2*a)*contractionSectorPurity f a := by
  let X:=complexContractionVec (fun _=>u) (gradeEmbed f)
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  have hsplit (I J:Finset (Fin d)) : ‖X (I,J)‖^2 =
      ∑ a∈Finset.range (p+1),if I.card=a ∧ J.card=a then ‖X (I,J)‖^2 else 0 := by
    by_cases hg:I.card=J.card ∧ I.card≤p
    · rw [Finset.sum_eq_single I.card]
      · simp [hg.1]
      · intro a _ hne
        simp [Ne.symm hne]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))
    · have hn: I.card≠J.card ∨ p<I.card:=by omega
      have hx: X (I,J)=0:=complexContractionVec_eq_zero_outside u f I J hn
      simp [hx]
  change (∑ I:Finset (Fin d),∑ J:Finset (Fin d),‖X (I,J)‖^2)=_
  rw [show (∑ I:Finset (Fin d),∑ J:Finset (Fin d),‖X (I,J)‖^2)=
    ∑ I:Finset (Fin d),∑ J:Finset (Fin d),∑ a∈Finset.range (p+1),if I.card=a ∧ J.card=a then ‖X (I,J)‖^2 else 0 by
      apply Finset.sum_congr rfl
      intro I _
      apply Finset.sum_congr rfl
      intro J _
      exact hsplit I J]
  rw [show (∑ I:Finset (Fin d),∑ J:Finset (Fin d),∑ a∈Finset.range (p+1),if I.card=a ∧ J.card=a then ‖X (I,J)‖^2 else 0)=
      ∑ a∈Finset.range (p+1),∑ I:Finset (Fin d),∑ J:Finset (Fin d),if I.card=a ∧ J.card=a then ‖X (I,J)‖^2 else 0 by
        calc
          _ = ∑ I:Finset (Fin d),∑ a∈Finset.range (p+1),∑ J:Finset (Fin d),if I.card=a ∧ J.card=a then ‖X (I,J)‖^2 else 0 := by
            apply Finset.sum_congr rfl
            intro I _
            exact Finset.sum_comm
          _ = _ := Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  have hap:a≤p:=by have :=Finset.mem_range.mp ha; omega
  let P:=fun I:Finset (Fin d)=>I.card=a
  let g:=fun I:Finset (Fin d)=>∑ J:Finset (Fin d),if I.card=a ∧ J.card=a then ‖X (I,J)‖^2 else 0
  change (∑ I,g I)=_
  rw [← Fintype.sum_subtype_add_sum_subtype P g]
  have hz:(∑ I:{I:Finset (Fin d)//¬P I},g I.val)=0:=by
    apply Finset.sum_eq_zero
    intro I _
    have hI:=I.property
    change I.val.card≠a at hI
    simp [g,hI]
  rw [hz,add_zero]
  unfold contractionSectorPurity
  rw [dif_pos hap]
  unfold remainingPurity
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  unfold g
  let q:=fun J:Finset (Fin d)=>if I.val.card=a ∧ J.card=a then ‖X (I.val,J)‖^2 else 0
  change (∑ J,q J)=_
  rw [← Fintype.sum_subtype_add_sum_subtype P q]
  have hz':(∑ J:{J:Finset (Fin d)//¬P J},q J.val)=0:=by
    apply Finset.sum_eq_zero
    intro J _
    have hJ:=J.property
    change J.val.card≠a at hJ
    simp [q,hJ]
  rw [hz',add_zero]
  apply Finset.sum_congr rfl
  intro J _
  have hI:I.val.card=a:=I.property
  have hJ:J.val.card=a:=J.property
  simp only [q,hI,hJ,true_and,if_true]
  let f':Form d (p-a+a):=regrade (by omega) f
  have he:gradeEmbed f'=gradeEmbed f:=gradeEmbed_regrade _ _
  change ‖complexContractionVec (fun _=>u) (gradeEmbed f) (I.val,J.val)‖^2=_
  rw [← he,complexContractionVec_constant_coeff u f' I J]
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,mul_pow,← pow_mul]
  rw [show (p-a)*2=2*(p-a) by omega,show a*2=2*a by omega]
  rw [← abs_pow,abs_of_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _ : 0≤(u/dilationG u)^(2*(p-a))),
      ← abs_pow,abs_of_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _ : 0≤((dilationG u)⁻¹)^(2*a))]

theorem rotationReturn_constant_polynomial {d p:ℕ} (u:ℝ) (f:Form d p) :
    (⟪tensorVec (gradeEmbed f) (gradeEmbed f),
      exchangeRotationWeighted (fun _=>u) Finset.univ (tensorVec (gradeEmbed f) (gradeEmbed f))⟫_ℂ).re =
      ∑ a ∈ Finset.range (p+1),
        (u/dilationG u)^(2*(p-a))*((dilationG u)⁻¹)^(2*a)*contractionSectorPurity f a := by
  rw [← complexContractionVec_norm_eq_inner _ _ p (fun S hS=>by simp [gradeEmbed_at,hS]),
      Complex.ofReal_re,complexContractionVec_const_norm]

end YangEvenCuts
