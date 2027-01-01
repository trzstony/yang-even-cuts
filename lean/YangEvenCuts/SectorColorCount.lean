import YangEvenCuts.SectorColorLabels
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 750000
variable {ι:Type*} [DecidableEq ι]

def sectorSmallColors (M:Finset ι) (l:ℕ):Finset (Finset ι):=M.powerset.filter (fun K=>K.card≤l)

theorem sectorSmallColors_half (M:Finset ι) (l:ℕ) (h:M.card≤2*l):
    2^M.card≤2*(sectorSmallColors M l).card:=by
  classical
  let A:=sectorSmallColors M l
  let B:=M.powerset.filter (fun K=>¬K.card≤l)
  have hAB:A.card+B.card=M.powerset.card:=by
    unfold A B sectorSmallColors
    exact Finset.card_filter_add_card_filter_not _
  have hBA:B.card≤A.card:=by
    apply Finset.card_le_card_of_injOn (fun K=>M\K)
    · intro K hK
      obtain ⟨hsub,hc⟩:=Finset.mem_filter.mp hK
      have hs:=Finset.mem_powerset.mp hsub
      have hK':(M\K).card≤l:=by rw [Finset.card_sdiff_of_subset hs]; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,hK'⟩
    · intro K hK J hJ he
      have hk:=Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
      have hj:=Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
      have H:=congrArg (fun T=>M\T) he
      have hk':M\(M\K)=K:=by ext i; simp only [Finset.mem_sdiff]; have H:i∈K→i∈M:=fun hi=>hk hi; tauto
      have hj':M\(M\J)=J:=by ext i; simp only [Finset.mem_sdiff]; have H:i∈J→i∈M:=fun hi=>hj hi; tauto
      rwa [hk',hj'] at H
  rw [Finset.card_powerset] at hAB
  change 2^M.card≤2*A.card
  omega

def sectorRetained (S A B C:Finset ι) (l:ℕ):Finset (Finset ι):=
  S.powerset.filter (fun D=>A⊆D ∧ Disjoint B D ∧ (D∩C).card≤l)

theorem sectorRetained_lower (S A B C:Finset ι) (l j:ℕ)
    (hA:A⊆S) (hB:B⊆S) (hC:C⊆S)
    (hAB:Disjoint A B) (hAC:Disjoint A C) (hBC:Disjoint B C)
    (hforced:A.card+B.card=2*j) (hCsize:C.card≤2*l):
    2^S.card≤(2^(2*j+1))*(sectorRetained S A B C l).card:=by
  classical
  let R:=S\(A∪B∪C)
  have hABC:A∪B∪C⊆S:=Finset.union_subset (Finset.union_subset hA hB) hC
  have hRC:Disjoint R C:=Finset.disjoint_left.mpr (fun i hi hj=>(Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ hj))
  have hRA:Disjoint R A:=Finset.disjoint_left.mpr (fun i hi hj=>(Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hj)))
  have hRB:Disjoint R B:=Finset.disjoint_left.mpr (fun i hi hj=>(Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hj)))
  let P:Finset (Finset ι×Finset ι):=(sectorSmallColors C l).product R.powerset
  let F:=fun p:Finset ι×Finset ι=>A∪p.1∪p.2
  have hsub (p:Finset ι×Finset ι) (hp:p∈P):p.1⊆C∧p.2⊆R:=
    ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1,Finset.mem_powerset.mp (Finset.mem_product.mp hp).2⟩
  have hF (p:Finset ι×Finset ι) (hp:p∈P):F p∈sectorRetained S A B C l:=by
    obtain ⟨h1,h2⟩:=hsub p hp
    have h2S:p.2⊆S:=h2.trans Finset.sdiff_subset
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.union_subset (Finset.union_subset hA (h1.trans hC)) h2S),?_,?_,?_⟩
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨hAB.symm,hBC.mono_right h1⟩,hRB.symm.mono_right h2⟩
    · have HH:(F p∩C)=p.1:=by
        ext i
        simp only [F,Finset.mem_inter,Finset.mem_union]
        have H1:¬(i∈A∧i∈C):=fun H=>Finset.disjoint_left.mp hAC H.1 H.2
        have H2:¬(i∈p.2∧i∈C):=fun H=>Finset.disjoint_left.mp hRC (h2 H.1) H.2
        have H3:i∈p.1→i∈C:=fun h=>h1 h
        tauto
      rw [HH]
      exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
  have hinj:Set.InjOn F ↑P:=by
    intro p hp q hq he
    obtain ⟨hp1,hp2⟩:=hsub p hp
    obtain ⟨hq1,hq2⟩:=hsub q hq
    have recover (p:Finset ι×Finset ι) (h1:p.1⊆C) (h2:p.2⊆R):F p∩C=p.1 ∧ F p∩R=p.2:=by
      constructor
      · ext i
        simp only [F,Finset.mem_inter,Finset.mem_union]
        have H1:¬(i∈A∧i∈C):=fun H=>Finset.disjoint_left.mp hAC H.1 H.2
        have H2:¬(i∈p.2∧i∈C):=fun H=>Finset.disjoint_left.mp hRC (h2 H.1) H.2
        have H3:i∈p.1→i∈C:=fun h=>h1 h
        tauto
      · ext i
        simp only [F,Finset.mem_inter,Finset.mem_union]
        have H1:¬(i∈A∧i∈R):=fun H=>Finset.disjoint_left.mp hRA H.2 H.1
        have H2:¬(i∈p.1∧i∈R):=fun H=>Finset.disjoint_left.mp hRC H.2 (h1 H.1)
        have H3:i∈p.2→i∈R:=fun h=>h2 h
        tauto
    have H1:=recover p hp1 hp2
    have H2:=recover q hq1 hq2
    rw [he] at H1
    exact Prod.ext (H1.1.symm.trans H2.1) (H1.2.symm.trans H2.2)
  have hn:P.card≤(sectorRetained S A B C l).card:=Finset.card_le_card_of_injOn F hF hinj
  unfold P at hn
  change ((sectorSmallColors C l) ×ˢ R.powerset).card≤_ at hn
  rw [Finset.card_product,Finset.card_powerset] at hn
  have hsmall:=sectorSmallColors_half C l hCsize
  have hr:S.card=2*j+C.card+R.card:=by
    have Hc:((A∪B)∪C).card≤S.card:=Finset.card_le_card hABC
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC,hBC⟩),Finset.card_union_of_disjoint hAB] at Hc
    unfold R
    rw [Finset.card_sdiff_of_subset hABC,Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC,hBC⟩),Finset.card_union_of_disjoint hAB]
    omega
  rw [hr,pow_add,pow_add,pow_succ]
  calc
    _≤(2^(2*j)*2)*((sectorSmallColors C l).card*2^R.card):=by
      calc
        _=2^(2*j)*(2^C.card*2^R.card):=by ring
        _≤2^(2*j)*((2*(sectorSmallColors C l).card)*2^R.card):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsmall)
        _=_:=by ring
    _≤_:=Nat.mul_le_mul_left _ hn

end YangEvenCuts
