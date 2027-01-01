import YangEvenCuts.DoubleHodge
import YangEvenCuts.TwoCopyExchangeCoordinates

namespace YangEvenCuts
open scoped BigOperators Matrix Kronecker
section
variable {d:ℕ}

theorem copyCre_apply (i:Fin d) (x:CopyFock (Fin d)) (S T:Finset (Fin d)) :
    copyCre i x (S,T)=if i∈S ∧ i∈T then
      Reused.sg i (S.erase i)*Reused.sg i (T.erase i)*x (S.erase i,T.erase i) else 0 := by
  rw [copyCre_eq,Reused.star_ann]
  unfold tensorOp
  change ((coordMatrix (Reused.cre i) ⊗ₖ coordMatrix (Reused.cre i))*ᵥ WithLp.ofLp x) (S,T)=_
  simp only [Matrix.mulVec,dotProduct,Matrix.kroneckerMap_apply,cre_coordMatrix]
  by_cases hs:i∈S <;> by_cases ht:i∈T
  · simp only [hs,ht,and_self,if_true]
    rw [Finset.sum_eq_single (S.erase i,T.erase i)]
    · simp
    · intro P _ hn
      by_cases hS:P.1=S.erase i
      · have hT:P.2≠T.erase i:=fun hT=>hn (Prod.ext hS hT)
        simp [hT]
      · simp [hS]
    · simp
  · simp [hs,ht]
  · simp [hs,ht]
  · simp [hs,ht]

theorem evenCopy_copyCre (i:Fin d) (x:CopyFock (Fin d)) (hx:EvenCopy x) :
    EvenCopy (copyCre i x) := by
  intro S T hn
  rw [copyCre_apply]
  by_cases h:i∈S ∧ i∈T
  · rw [if_pos h,hx _ _,mul_zero]
    intro he
    obtain ⟨a,ha⟩:=he
    have hS:=Finset.card_erase_of_mem h.1
    have hT:=Finset.card_erase_of_mem h.2
    have hpS:=Finset.card_pos.mpr ⟨i,h.1⟩
    have hpT:=Finset.card_pos.mpr ⟨i,h.2⟩
    apply hn
    refine ⟨a+1,?_⟩
    omega
  · rw [if_neg h]

theorem evenCopy_copyAnn (i:Fin d) (x:CopyFock (Fin d)) (hx:EvenCopy x) :
    EvenCopy (copyAnn i x) := by
  intro S T hn
  rw [copyAnn_apply]
  by_cases h:i∉S ∧ i∉T
  · rw [if_pos h,hx _ _,mul_zero]
    intro he
    obtain ⟨a,ha⟩:=he
    rw [Finset.card_insert_of_notMem h.1,Finset.card_insert_of_notMem h.2] at ha
    apply hn
    exact ⟨a-1,by omega⟩
  · rw [if_neg h]

theorem complement_total_even {S T:Finset (Fin d)} (h:Even (S.card+T.card)) :
    Even ((Sᶜ).card+(Tᶜ).card) := by
  obtain ⟨a,ha⟩:=h
  have hS:(Sᶜ).card+S.card=d:=by rw [Finset.card_compl,Fintype.card_fin]; have :=Finset.card_le_univ S; rw [Fintype.card_fin] at this; omega
  have hT:(Tᶜ).card+T.card=d:=by rw [Finset.card_compl,Fintype.card_fin]; have :=Finset.card_le_univ T; rw [Fintype.card_fin] at this; omega
  exact ⟨d-a,by omega⟩

theorem doubleHodge_copyCre (i:Fin d) (x:CopyFock (Fin d)) (hx:EvenCopy x) :
    doubleHodge (copyCre i x)=copyAnn i (doubleHodge x) := by
  ext P
  obtain ⟨S,T⟩:=P
  rw [doubleHodge_apply,copyCre_apply,copyAnn_apply]
  by_cases h:i∉S ∧ i∉T
  · have hs:i∈Sᶜ:=Finset.mem_compl.mpr h.1
    have ht:i∈Tᶜ:=Finset.mem_compl.mpr h.2
    rw [if_pos ⟨hs,ht⟩,if_pos h,doubleHodge_apply,compl_insert_eq_erase,compl_insert_eq_erase]
    by_cases he:Even (S.card+T.card)
    · let K:Finset (Fin d):=(Sᶜ).erase i
      let L:Finset (Fin d):=(Tᶜ).erase i
      have hK:insert i K=Sᶜ:=Finset.insert_erase hs
      have hL:insert i L=Tᶜ:=Finset.insert_erase ht
      have hks:(Kᶜ).erase i=S:=by rw [show Kᶜ=insert i S from by dsimp [K]; rw [compl_erase_eq_insert,compl_compl],Finset.erase_insert h.1]
      have hlt:(Lᶜ).erase i=T:=by rw [show Lᶜ=insert i T from by dsimp [L]; rw [compl_erase_eq_insert,compl_compl],Finset.erase_insert h.2]
      have hKM:=hodgeSign_move K i (Finset.notMem_erase _ _)
      have hLM:=hodgeSign_move L i (Finset.notMem_erase _ _)
      rw [hK,hks] at hKM
      rw [hL,hlt] at hLM
      have hc:=complement_total_even he
      have hcK:=Finset.card_erase_of_mem hs
      have hcL:=Finset.card_erase_of_mem ht
      have hposK:=Finset.card_pos.mpr ⟨i,hs⟩
      have hposL:=Finset.card_pos.mpr ⟨i,ht⟩
      have hKL:Even (K.card+L.card):=by
        obtain ⟨n,hn⟩:=hc
        dsimp [K,L]
        exact ⟨n-1,by omega⟩
      have hp:(-1:ℂ)^K.card*(-1:ℂ)^L.card=1:=by rw [← pow_add,hKL.neg_one_pow]
      change hodgeSign Sᶜ*hodgeSign Tᶜ*star (Reused.sg i K*Reused.sg i L*x (K,L))=
        Reused.sg i S*Reused.sg i T*(hodgeSign K*hodgeSign L*star (x (K,L)))
      simp only [star_mul,show ∀ A:Finset (Fin d),star (Reused.sg i A)=Reused.sg i A from Reused.conj_sg i]
      calc
        _ = (hodgeSign Sᶜ*Reused.sg i K)*(hodgeSign Tᶜ*Reused.sg i L)*star (x (K,L)) := by ring
        _ = _ := by rw [hKM,hLM]; calc
          _ = ((-1:ℂ)^K.card*(-1:ℂ)^L.card)*(Reused.sg i S*Reused.sg i T*(hodgeSign K*hodgeSign L*star (x (K,L)))) := by ring
          _ = _ := by rw [hp,one_mul]
    · have hz: x ((Sᶜ).erase i,(Tᶜ).erase i)=0:=by
        apply hx
        intro he'
        have hS:((Sᶜ).erase i).card+S.card+1=d:=by
          rw [Finset.card_erase_of_mem hs,Finset.card_compl,Fintype.card_fin]
          have hp:=Finset.card_pos.mpr ⟨i,hs⟩
          rw [Finset.card_compl,Fintype.card_fin] at hp
          omega
        have hT:((Tᶜ).erase i).card+T.card+1=d:=by
          rw [Finset.card_erase_of_mem ht,Finset.card_compl,Fintype.card_fin]
          have hp:=Finset.card_pos.mpr ⟨i,ht⟩
          rw [Finset.card_compl,Fintype.card_fin] at hp
          omega
        obtain ⟨a,ha⟩:=he'
        apply he
        exact ⟨d-a-1,by omega⟩
      simp [hz]
  · have hn:¬(i∈Sᶜ ∧ i∈Tᶜ):=by simpa using h
    rw [if_neg hn,if_neg h,star_zero,mul_zero]

end
end YangEvenCuts
