import YangEvenCuts.WedgeOverlapCollapse

namespace YangEvenCuts
open scoped BigOperators

theorem disjoint_singleSet_eq_union {d:ℕ} (S T:Finset (Fin d)) (h:Disjoint S T) :
    singleSet S T=S∪T := by
  ext i
  have hh:¬(i∈S ∧ i∈T):=fun he=>Finset.disjoint_left.mp h he.1 he.2
  simp only [singleSet,Finset.mem_union,Finset.mem_sdiff]
  tauto

theorem wedgeMask_sign {d:ℕ} (S T M:Finset (Fin d)) (h:Disjoint S T) (hm:M⊆singleSet S T)
    (hp:S.card=(switchSet S T M).card) (hq:Even T.card) :
    (-1:ℂ)^((T\S)\M).card*shuffleSign (singleSet S T\M) M =
      shuffleSign S T*shuffleSign (switchSet S T M) (switchSet T S M) := by
  let K := S\M
  let L := T\M
  let I := S∩M
  let J := T∩M
  have hlabels:removalLabelsOK (K,L,I,J) := by
    rw [removalLabels_pointwise]
    intro i
    have hh:¬(i∈S ∧ i∈T):=fun hh=>Finset.disjoint_left.mp h hh.1 hh.2
    simp only [K,L,I,J,Prod.fst,Prod.snd,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have hKL:Disjoint K L := h.mono (Finset.sdiff_subset) (Finset.sdiff_subset)
  have hIJ:Disjoint I J := h.mono Finset.inter_subset_left Finset.inter_subset_left
  have hS:K∪I=S := by ext i; simp [K,I] <;> tauto
  have hT:L∪J=T := by ext i; simp [L,J] <;> tauto
  have hS':K∪J=switchSet S T M := rfl
  have hT':L∪I=switchSet T S M := rfl
  have hM:singleSet I J=M := by
    ext i
    have hh:¬(i∈S ∧ i∈T):=fun hh=>Finset.disjoint_left.mp h hh.1 hh.2
    have hm' := hm (x:=i)
    simp only [I,J,singleSet,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter] at *
    tauto
  have hstat:singleSet K L=singleSet S T\M := by
    rw [disjoint_singleSet_eq_union K L hKL,disjoint_singleSet_eq_union S T h]
    ext i; simp [K,L]; tauto
  have hL: (T\S)\M=L := by
    ext i
    have hh:¬(i∈S ∧ i∈T):=fun hh=>Finset.disjoint_left.mp h hh.1 hh.2
    simp only [L,Finset.mem_sdiff]
    tauto
  have hIJsizes:I.card=J.card := by
    have h₁:=Finset.card_union_of_disjoint hlabels.1
    have h₂:=Finset.card_union_of_disjoint hlabels.2.1
    change (K∪I).card=K.card+I.card at h₁
    change (K∪J).card=K.card+J.card at h₂
    rw [hS] at h₁
    rw [hS'] at h₂
    omega
  have hq':Even (L.card+J.card) := by rw [← Finset.card_union_of_disjoint hlabels.2.2.2,hT]; exact hq
  have hsign:=wedge_overlap_sign K L I J hlabels hKL hIJ hIJsizes hq'
  rw [hS,hT,hS',hT',removalPairSigns_symmDiff] at hsign
  change _ = (-1:ℂ)^L.card*shuffleSign (singleSet K L) (singleSet I J) at hsign
  rw [hM] at hsign
  rw [← hstat,hL]
  exact hsign.symm

theorem overlapDisjointTerm_wedge {d:ℕ} (x y:Reused.Fk (Fin d)) (p q:ℕ)
    (hx:∀ S,S.card≠p→x S=0) (hy:∀ S,S.card≠q→y S=0) (hq:Even q)
    (S T M:Finset (Fin d)) (h:Disjoint S T) (hm:M⊆singleSet S T) :
    overlapDisjointTerm x y S T M =
      shuffleSign S T*shuffleSign (switchSet S T M) (switchSet T S M)*
        x S*x (switchSet S T M)*y (switchSet T S M)*y T := by
  unfold overlapDisjointTerm
  by_cases hp:S.card=p
  · by_cases hp':(switchSet S T M).card=p
    · by_cases hq':T.card=q
      · rw [wedgeMask_sign S T M h hm (hp.trans hp'.symm) (by rw [hq']; exact hq)]
      · simp [hy _ hq']
    · simp [hx _ hp']
  · simp [hx _ hp]

end YangEvenCuts
