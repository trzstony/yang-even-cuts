import YangEvenCuts.SectorColorCount
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 750000
variable {ι:Type*} [DecidableEq ι]
theorem sectorRetained_exact (S A B C:Finset ι) (l:ℕ)
    (hA:A⊆S) (hB:B⊆S) (hC:C⊆S)
    (hAB:Disjoint A B) (hAC:Disjoint A C) (hBC:Disjoint B C)
    : (sectorRetained S A B C l).card=(sectorSmallColors C l).card*2^(S.card-(A.card+B.card+C.card)):=by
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

  have he:P.image F=sectorRetained S A B C l:=by
    ext D
    constructor
    · intro hp
      obtain ⟨p,hpP,hpD⟩:=Finset.mem_image.mp hp
      rw [←hpD]
      exact hF p hpP
    · intro hD
      obtain ⟨hDS,ha,hBdis,hc⟩:=Finset.mem_filter.mp hD
      have hsubD:=Finset.mem_powerset.mp hDS
      let p:Finset ι×Finset ι:=(D∩C,D∩R)
      have hp:p∈P:=by
        apply Finset.mem_product.mpr
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,hc⟩,Finset.mem_powerset.mpr Finset.inter_subset_right⟩
      refine Finset.mem_image.mpr ⟨p,hp,?_⟩
      ext i
      simp only [F,p,Finset.mem_union,Finset.mem_inter,R,Finset.mem_sdiff]
      have H1:i∈A→i∈D:=fun H=>ha H
      have H2:i∈D→i∈S:=fun H=>hsubD H
      have H3:¬(i∈B∧i∈D):=fun H=>Finset.disjoint_left.mp hBdis H.1 H.2
      tauto
  rw [←he,Finset.card_image_of_injOn hinj]
  have hR:R.card=S.card-(A.card+B.card+C.card):=by
    unfold R
    rw [Finset.card_sdiff_of_subset hABC,Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC,hBC⟩),Finset.card_union_of_disjoint hAB]
  change ((sectorSmallColors C l) ×ˢ R.powerset).card=_
  rw [Finset.card_product,Finset.card_powerset,hR]

end YangEvenCuts
