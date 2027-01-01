import YangEvenCuts.SectorColorArray
import YangEvenCuts.SectorColorRestore
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 800000
variable {ι:Type*} [DecidableEq ι] [Fintype ι]
abbrev SectorLabelTriple (ι:Type*):=Finset ι×Finset ι×Finset ι

theorem sectorArray_label_fixed (a q:ℕ) (u v w:Finset ι→ℝ):
    (∑ L:SectorLabelTriple ι,if Disjoint L.1 L.2.1∧L.1∪L.2.1=L.2.2∧L.1.card=a∧L.2.1.card=q then
      u L.1*v L.2.1*w L.2.2 else 0)=sectorArrayTriple a q u v w:=by
  classical
  rw [←Finset.sum_filter]
  unfold sectorArrayTriple sectorArrayConv
  simp only [Finset.sum_mul]
  rw [Finset.sum_sigma']
  apply Finset.sum_bij (fun L _ => ⟨L.2.2,L.1⟩)
  · intro L hL
    obtain ⟨hd,he,ha,hq⟩:Disjoint L.1 L.2.1∧L.1∪L.2.1=L.2.2∧L.1.card=a∧L.2.1.card=q:=(Finset.mem_filter.mp hL).2
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,Finset.mem_powersetCard.mpr ⟨he ▸ Finset.subset_union_left,ha⟩⟩
    rw [←he,Finset.card_union_of_disjoint hd,ha,hq]
  · intro L hL M hM hh
    have h1:L.2.2=M.2.2:=congrArg Sigma.fst hh
    have h2:L.1=M.1:=congrArg Sigma.snd hh
    obtain ⟨hd,he,_,_⟩:Disjoint L.1 L.2.1∧L.1∪L.2.1=L.2.2∧L.1.card=a∧L.2.1.card=q:=(Finset.mem_filter.mp hL).2
    obtain ⟨hd',he',_,_⟩:Disjoint M.1 M.2.1∧M.1∪M.2.1=M.2.2∧M.1.card=a∧M.2.1.card=q:=(Finset.mem_filter.mp hM).2
    have H:L.2.2\L.1=L.2.1:=by rw [←he,Finset.union_sdiff_cancel_left hd]
    have H':M.2.2\M.1=M.2.1:=by rw [←he',Finset.union_sdiff_cancel_left hd']
    rw [h1,h2,H'] at H
    exact Prod.ext h2 (Prod.ext H.symm h1)
  · intro p hp
    have hB: p.1.card=a+q:=(Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).1).2
    obtain ⟨hP,ha⟩:=Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).2
    refine ⟨(p.2,p.1\p.2,p.1),Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.disjoint_sdiff,Finset.union_sdiff_of_subset hP,ha,?_⟩,rfl⟩
    rw [Finset.card_sdiff_of_subset hP,hB,ha]
    omega
  · intro L hL
    obtain ⟨hd,he,_,_⟩:Disjoint L.1 L.2.1∧L.1∪L.2.1=L.2.2∧L.1.card=a∧L.2.1.card=q:=(Finset.mem_filter.mp hL).2
    change u L.1*v L.2.1*w L.2.2=u L.1*v (L.2.2\L.1)*w L.2.2
    rw [←he,Finset.union_sdiff_cancel_left hd]

theorem sectorArray_label_grouped (a:ℕ) (Q:Finset ℕ) (u v w:Finset ι→ℝ):
    (∑ L:SectorLabelTriple ι,if Disjoint L.1 L.2.1∧L.1∪L.2.1=L.2.2∧L.1.card=a∧L.2.1.card∈Q then
      u L.1*v L.2.1*w L.2.2 else 0)=∑ q∈Q,sectorArrayTriple a q u v w:=by
  classical
  simp only [←sectorArray_label_fixed]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro L hL
  let H:=Disjoint L.1 L.2.1∧L.1∪L.2.1=L.2.2∧L.1.card=a
  by_cases h:H
  · simp only [h.1,h.2.1,h.2.2,true_and]
    rw [Finset.sum_ite_eq]
  · have hnot (q:ℕ):¬(Disjoint L.1 L.2.1∧L.1∪L.2.1=L.2.2∧L.1.card=a∧L.2.1.card=q):=fun H=>h ⟨H.1,H.2.1,H.2.2.1⟩
    rw [if_neg (fun H=>h ⟨H.1,H.2.1,H.2.2.1⟩)]
    simp [hnot]

end YangEvenCuts
