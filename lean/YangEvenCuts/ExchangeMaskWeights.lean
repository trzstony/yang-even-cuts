import YangEvenCuts.ExchangeLabelEquiv
import YangEvenCuts.ExchangeLocalWeights

namespace YangEvenCuts
open scoped BigOperators
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]

noncomputable def exchangeA (w:ι→ℝ) (i:ι) := w i/dilationG (w i)
noncomputable def exchangeB (w:ι→ℝ) (i:ι) := (dilationG (w i))⁻¹

noncomputable def unsignedMaskWeight (w:ι→ℝ) (S T M:Finset ι) : ℂ :=
  fockWeight (exchangeA w) (singleSet S T\M)*fockWeight (exchangeB w) M

noncomputable def doubleMaskWeight (w:ι→ℝ) (D E:Finset ι) : ℂ :=
  ∏ i∈E, if i∈D then (exchangeB w i:ℂ)^2 else (exchangeA w i:ℂ)^2

theorem exchangeMaskWeight_zero (w:ι→ℝ) (S T M:Finset ι) (h:¬M⊆singleSet S T) :
    exchangeMaskWeight w S T Finset.univ M=0 := by
  classical
  rw [Finset.subset_iff] at h
  push_neg at h
  obtain ⟨i,hi,hN⟩:=h
  unfold exchangeMaskWeight
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [hi,exchangeSwitch,hN]

theorem fockWeight_univ_ite (b:ι→ℝ) (S:Finset ι) :
    fockWeight b S=∏ i:ι, if i∈S then (b i:ℂ) else 1 := by
  unfold fockWeight
  rw [← Finset.prod_filter]
  congr 1
  ext i
  simp

theorem prod_sign_mem (M S:Finset ι) :
    (∏ i∈M, if i∈S then (-1:ℂ) else 1)=(-1:ℂ)^(M∩S).card := by
  rw [← Finset.prod_filter,Finset.prod_const]
  congr 2

theorem exchangeMaskWeight_signed {d:ℕ} (w:Fin d→ℝ) (S T M:Finset (Fin d))
    (h:M⊆singleSet S T) :
    exchangeMaskWeight w S T Finset.univ M=
      unsignedMaskWeight w S T M*(-1:ℂ)^(M∩S).card*shuffleSign M (singleSet S T) := by
  unfold exchangeMaskWeight unsignedMaskWeight
  rw [fockWeight_univ_ite,fockWeight_univ_ite,shuffleSign_prod_sg,← prod_sign_mem,
    show (∏ i∈M, if i∈S then (-1:ℂ) else 1)=∏ i:Fin d, if i∈M then (if i∈S then -1 else 1) else 1 by
      rw [← Finset.prod_filter (s:=Finset.univ) (fun i=>i∈M) (fun i=>if i∈S then (-1:ℂ) else 1)]
      congr 1; ext i; simp,
    show (∏ i∈M, Reused.sg i (singleSet S T))=∏ i:Fin d, if i∈M then Reused.sg i (singleSet S T) else 1 by
      rw [← Finset.prod_filter]; congr 1; ext i; simp]
  simp only [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hm:i∈M
  · have hN:=h hm
    simp [hm,hN,exchangeStay,exchangeSwitch,exchangeA,exchangeB,Finset.mem_sdiff]
  · by_cases hN:i∈singleSet S T <;> simp [hm,hN,exchangeStay,exchangeSwitch,exchangeA,exchangeB,Finset.mem_sdiff]

/-- Exact unsigned factor decomposition of the four-form contraction
coefficient. All double occupied labels are isolated in D. -/
theorem removalLabelWeight_eq (w:ι→ℝ) (K L I J:Finset ι)
    (h:removalLabelsOK (K,L,I,J)) :
    fockWeight (exchangeA w) K*fockWeight (exchangeA w) L*
      fockWeight (exchangeB w) I*fockWeight (exchangeB w) J =
      unsignedMaskWeight w (K∪I) (L∪J) (singleSet I J)*
        doubleMaskWeight w (I∩J) ((K∪I)∩(L∪J)) := by
  unfold unsignedMaskWeight doubleMaskWeight
  simp only [fockWeight_univ_ite]
  have he : (∏ i∈(K∪I)∩(L∪J), if i∈I∩J then (exchangeB w i:ℂ)^2 else (exchangeA w i:ℂ)^2)=
      ∏ i:ι, if i∈(K∪I)∩(L∪J) then (if i∈I∩J then (exchangeB w i:ℂ)^2 else (exchangeA w i:ℂ)^2) else 1 := by
    rw [← Finset.prod_filter]
    congr 1
    ext i
    simp
  rw [he]
  simp only [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have hh:=(removalLabels_pointwise _).mp h i
  change ¬(i∈K ∧ i∈I) ∧ ¬(i∈K ∧ i∈J) ∧ ¬(i∈L ∧ i∈I) ∧ ¬(i∈L ∧ i∈J) at hh
  by_cases hk:i∈K <;> by_cases hl:i∈L <;> by_cases hI:i∈I <;> by_cases hJ:i∈J <;>
    simp [singleSet,hk,hl,hI,hJ] at hh ⊢ <;> ring

/-- Summing over all double occupations removes the D weights exactly. -/
theorem doubleMaskWeight_sum (w:ι→ℝ) (E:Finset ι) :
    ∑ D∈E.powerset,doubleMaskWeight w D E=1 := by
  induction E using Finset.induction_on with
  | empty => simp [doubleMaskWeight]
  | insert i E hi ih =>
    rw [Finset.sum_powerset_insert hi]
    have hs : ∀ D∈E.powerset,doubleMaskWeight w D (insert i E)=
        (exchangeA w i:ℂ)^2*doubleMaskWeight w D E := by
      intro D hD
      have hn:i∉D:=fun hh=>hi ((Finset.mem_powerset.mp hD) hh)
      unfold doubleMaskWeight
      rw [Finset.prod_insert hi,if_neg hn]
    have ht : ∀ D∈E.powerset,doubleMaskWeight w (insert i D) (insert i E)=
        (exchangeB w i:ℂ)^2*doubleMaskWeight w D E := by
      intro D hD
      unfold doubleMaskWeight
      rw [Finset.prod_insert hi,if_pos (Finset.mem_insert_self _ _)]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      have hji:j≠i:=fun he=>hi (he ▸ hj)
      simp [Finset.mem_insert,hji]
    rw [Finset.sum_congr rfl hs,Finset.sum_congr rfl ht,← Finset.mul_sum,← Finset.mul_sum,ih,mul_one,mul_one]
    exact_mod_cast exchangeWeights_normalized (w i)

end
end YangEvenCuts
