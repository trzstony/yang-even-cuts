import YangEvenCuts.SectorPairedForces
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 650000
variable {ι:Type*} [DecidableEq ι]

def phasePartition (S:Finset ι) (r s t:ℕ) (X Y Z:Finset ι→ℂ) (c:ℂ):Prop:=
  ∀ I J K:Finset ι, I.card=r→J.card=s→K.card=t→
    Disjoint I J→Disjoint (I∪J) K→I∪J∪K=S→ X I*Y J*Z K=c

def phaseNonzero (S:Finset ι) (r:ℕ) (X:Finset ι→ℂ):Prop:=
  ∀ I:Finset ι,I⊆S→I.card=r→X I≠0

noncomputable def phaseRatio (X:Finset ι→ℂ) (i j:ι) (A:Finset ι):ℂ:=
  X (insert i A)/X (insert j A)

theorem phasePartition_swap12 (S:Finset ι) (r s t:ℕ) (X Y Z:Finset ι→ℂ) (c:ℂ)
    (h:phasePartition S r s t X Y Z c):phasePartition S s r t Y X Z c:=by
  intro I J K hI hJ hK hdis hdis' hU
  have H:=h J I K hJ hI hK hdis.symm (by rwa [Finset.union_comm]) (by rwa [Finset.union_comm J I])
  rw [mul_comm (Y I) (X J)]
  exact H

theorem phasePartition_swap23 (S:Finset ι) (r s t:ℕ) (X Y Z:Finset ι→ℂ) (c:ℂ)
    (h:phasePartition S r s t X Y Z c):phasePartition S r t s X Z Y c:=by
  intro I J K hI hJ hK hdis hdis' hU
  have hIK:Disjoint I K:=(Finset.disjoint_union_left.mp hdis').1
  have hJK:Disjoint J K:=(Finset.disjoint_union_left.mp hdis').2
  have hU':I∪K∪J=S:=by rw [Finset.union_assoc,Finset.union_comm K J,←Finset.union_assoc,hU]
  have H:=h I K J hI hK hJ hIK (Finset.disjoint_union_left.mpr ⟨hdis,hJK.symm⟩) hU'
  rw [mul_assoc,mul_comm (Z J) (Y K),←mul_assoc]
  exact H

theorem phase_ratio_exchange (S:Finset ι) (r s t:ℕ) (i j:ι) (hi:i∈S) (hj:j∈S) (hne:i≠j)
    (X Y Z:Finset ι→ℂ) (c:ℂ) (hcard:S.card=(r+1)+(s+1)+t)
    (hpart:phasePartition S (r+1) (s+1) t X Y Z c)
    (hx:phaseNonzero S (r+1) X) (hy:phaseNonzero S (s+1) Y) (hz:phaseNonzero S t Z)
    (A B:Finset ι) (hA:A⊆(S.erase i).erase j) (hB:B⊆(S.erase i).erase j)
    (ha:A.card=r) (hb:B.card=s) (hAB:Disjoint A B):
    phaseRatio X i j A=phaseRatio Y i j B:=by
  have hAi:i∉A:=fun H=>Finset.notMem_erase i S (Finset.mem_of_mem_erase (hA H))
  have hAj:j∉A:=fun H=>Finset.notMem_erase j (S.erase i) (hA H)
  have hBi:i∉B:=fun H=>Finset.notMem_erase i S (Finset.mem_of_mem_erase (hB H))
  have hBj:j∉B:=fun H=>Finset.notMem_erase j (S.erase i) (hB H)
  have hAS:A⊆S:=fun a ha=>Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hA ha))
  have hBS:B⊆S:=fun a ha=>Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hB ha))
  let I:=insert i A
  let J:=insert j B
  let I':=insert j A
  let J':=insert i B
  have hI:I.card=r+1:=by unfold I; rw [Finset.card_insert_of_notMem hAi,ha]
  have hJ:J.card=s+1:=by unfold J; rw [Finset.card_insert_of_notMem hBj,hb]
  have hI':I'.card=r+1:=by unfold I'; rw [Finset.card_insert_of_notMem hAj,ha]
  have hJ':J'.card=s+1:=by unfold J'; rw [Finset.card_insert_of_notMem hBi,hb]
  have hIS:I⊆S:=Finset.insert_subset hi hAS
  have hJS:J⊆S:=Finset.insert_subset hj hBS
  have hIS':I'⊆S:=Finset.insert_subset hj hAS
  have hJS':J'⊆S:=Finset.insert_subset hi hBS
  have hdis:Disjoint I J:=by
    apply Finset.disjoint_left.mpr
    intro k hk1 hk2
    change k∈insert i A at hk1
    change k∈insert j B at hk2
    simp only [Finset.mem_insert] at hk1 hk2
    rcases hk1 with rfl|hk1 <;> rcases hk2 with h|h
    · exact hne h
    · exact hBi h
    · exact hAj (h ▸ hk1)
    · exact Finset.disjoint_left.mp hAB hk1 h
  have hdis':Disjoint I' J':=by
    apply Finset.disjoint_left.mpr
    intro k hk1 hk2
    change k∈insert j A at hk1
    change k∈insert i B at hk2
    simp only [Finset.mem_insert] at hk1 hk2
    rcases hk1 with rfl|hk1 <;> rcases hk2 with h|h
    · exact hne h.symm
    · exact hBj h
    · exact hAi (h ▸ hk1)
    · exact Finset.disjoint_left.mp hAB hk1 h
  have he:I∪J=I'∪J':=by ext k; simp [I,J,I',J']; tauto
  let K:=S\(I∪J)
  have hK:K.card=t:=by
    unfold K
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hIS hJS),Finset.card_union_of_disjoint hdis,hI,hJ,hcard]
    omega
  have hKd:Disjoint (I∪J) K:=Finset.disjoint_sdiff
  have hKu:I∪J∪K=S:=Finset.union_sdiff_of_subset (Finset.union_subset hIS hJS)
  have H:=hpart I J K hI hJ hK hdis hKd hKu
  have H':=hpart I' J' K hI' hJ' hK hdis' (by rw [←he]; exact hKd) (by rw [←he]; exact hKu)
  have hZ:Z K≠0:=hz K Finset.sdiff_subset hK
  have hprod:X I*Y J=X I'*Y J':=mul_right_cancel₀ hZ (H.trans H'.symm)
  unfold phaseRatio
  exact (div_eq_div_iff (hx I' hIS' hI') (hy J hJS hJ)).mpr (hprod.trans (mul_comm _ _))

end YangEvenCuts
