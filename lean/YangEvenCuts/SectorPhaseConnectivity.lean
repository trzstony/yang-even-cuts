import YangEvenCuts.SectorPhaseExchange
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 650000
variable {ι:Type*} [DecidableEq ι]

theorem phase_exchange_connected {AType:Type*} (S:Finset ι) (r:ℕ) (F:Finset ι→AType)
    (hstep:∀ A B:Finset ι,A⊆S→B⊆S→A.card=r→B.card=r→(A∪B).card≤r+1→F A=F B):
    ∀ A B:Finset ι,A⊆S→B⊆S→A.card=r→B.card=r→F A=F B:=by
  classical
  intro A B hAS hBS ha hb
  let D:= (A\B).card
  have H:∀ d:ℕ,∀ A:Finset ι,(A\B).card=d→A⊆S→A.card=r→F A=F B:=by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro A hd hA hcard
      by_cases he:A=B
      · rw [he]
      have hAB:¬A⊆B:=fun H=>he (Finset.eq_of_subset_of_card_le H (by omega))
      have hBA:¬B⊆A:=fun H=>he (Finset.eq_of_subset_of_card_le H (by omega)).symm
      obtain ⟨i,hiA,hiB⟩:=Finset.not_subset.mp hAB
      obtain ⟨j,hjB,hjA⟩:=Finset.not_subset.mp hBA
      let C:=insert j (A.erase i)
      have hjC:j∉A.erase i:=fun H=>hjA (Finset.mem_of_mem_erase H)
      have hCS:C⊆S:=Finset.insert_subset (hBS hjB) ((Finset.erase_subset _ _).trans hA)
      have hCc:C.card=r:=by unfold C; rw [Finset.card_insert_of_notMem hjC,Finset.card_erase_of_mem hiA]; have hc:0<A.card:=Finset.card_pos.mpr ⟨i,hiA⟩; omega
      have hU:(A∪C).card≤r+1:=by
        have HU:A∪C⊆insert j A:=by
          intro k hk
          rcases Finset.mem_union.mp hk with hk|hk
          · exact Finset.mem_insert_of_mem hk
          · rcases Finset.mem_insert.mp hk with rfl|hk
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hk)
        exact (Finset.card_le_card HU).trans (by rw [Finset.card_insert_of_notMem hjA,hcard])
      have hdiff:C\B=(A\B).erase i:=by
        ext k
        simp only [C,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
        constructor
        · rintro ⟨(rfl|⟨hne,hk⟩),hnb⟩
          · exact False.elim (hnb hjB)
          · exact ⟨hne,hk,hnb⟩
        · rintro ⟨hne,hk,hnb⟩
          exact ⟨Or.inr ⟨hne,hk⟩,hnb⟩
      have hlt:(C\B).card<d:=by
        rw [hdiff,←hd]
        exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨hiA,hiB⟩)
      exact (hstep A C hA hCS hcard hCc hU).trans (ih _ hlt C rfl hCS hCc)
  exact H D A rfl hAS ha

theorem phase_disjoint_base (U A:Finset ι) (hA:A⊆U) (s:ℕ) (hsize:A.card+s≤U.card):
    ∃ B:Finset ι,B⊆U∧B.card=s∧Disjoint A B:=by
  have hs:s≤(U\A).card:=by rw [Finset.card_sdiff_of_subset hA]; omega
  obtain ⟨B,hB,hc⟩:=Finset.exists_subset_card_eq hs
  exact ⟨B,hB.trans Finset.sdiff_subset,hc,Finset.disjoint_left.mpr (fun i hi hbi=>(Finset.mem_sdiff.mp (hB hbi)).2 hi)⟩

theorem phase_ratio_independent (S:Finset ι) (r s t:ℕ) (i j:ι) (hi:i∈S) (hj:j∈S) (hne:i≠j)
    (X Y Z:Finset ι→ℂ) (c:ℂ) (hcard:S.card=(r+1)+(s+1)+t) (ht:0<t)
    (hpart:phasePartition S (r+1) (s+1) t X Y Z c)
    (hx:phaseNonzero S (r+1) X) (hy:phaseNonzero S (s+1) Y) (hz:phaseNonzero S t Z):
    ∀ A A':Finset ι,A⊆(S.erase i).erase j→A'⊆(S.erase i).erase j→A.card=r→A'.card=r→
      phaseRatio X i j A=phaseRatio X i j A':=by
  let U:=(S.erase i).erase j
  have hj':j∈S.erase i:=Finset.mem_erase.mpr ⟨hne.symm,hj⟩
  have hU:U.card=r+s+t:=by unfold U; rw [Finset.card_erase_of_mem hj',Finset.card_erase_of_mem hi]; omega
  apply phase_exchange_connected U r (phaseRatio X i j)
  intro A A' hA hA' ha ha' hUnion
  obtain ⟨B,hB,hBc,hdis⟩:=phase_disjoint_base U (A∪A') (Finset.union_subset hA hA') s (by omega)
  have H:=phase_ratio_exchange S r s t i j hi hj hne X Y Z c hcard hpart hx hy hz A B hA hB ha hBc (Finset.disjoint_union_left.mp hdis).1
  have H':=phase_ratio_exchange S r s t i j hi hj hne X Y Z c hcard hpart hx hy hz A' B hA' hB ha' hBc (Finset.disjoint_union_left.mp hdis).2
  exact H.trans H'.symm

theorem phase_ratio_cross (S:Finset ι) (r s t:ℕ) (i j:ι) (hi:i∈S) (hj:j∈S) (hne:i≠j)
    (X Y Z:Finset ι→ℂ) (c:ℂ) (hcard:S.card=(r+1)+(s+1)+t) (ht:0<t)
    (hpart:phasePartition S (r+1) (s+1) t X Y Z c)
    (hx:phaseNonzero S (r+1) X) (hy:phaseNonzero S (s+1) Y) (hz:phaseNonzero S t Z)
    (A B:Finset ι) (hA:A⊆(S.erase i).erase j) (hB:B⊆(S.erase i).erase j)
    (ha:A.card=r) (hb:B.card=s):
    phaseRatio X i j A=phaseRatio Y i j B:=by
  let U:=(S.erase i).erase j
  have hj':j∈S.erase i:=Finset.mem_erase.mpr ⟨hne.symm,hj⟩
  have hU:U.card=r+s+t:=by unfold U; rw [Finset.card_erase_of_mem hj',Finset.card_erase_of_mem hi]; omega
  obtain ⟨A',hA',ha',hdis⟩:=phase_disjoint_base U B hB r (by omega)
  exact (phase_ratio_independent S r s t i j hi hj hne X Y Z c hcard ht hpart hx hy hz A A' hA hA' ha ha').trans
    (phase_ratio_exchange S r s t i j hi hj hne X Y Z c hcard hpart hx hy hz A' B hA' hB ha' hb hdis.symm)

end YangEvenCuts
