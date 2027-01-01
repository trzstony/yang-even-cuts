import YangEvenCuts.BlockSetEquiv

namespace YangEvenCuts
open scoped BigOperators
section
variable {d e:ℕ}

theorem shuffleSign_map_order {m n:ℕ} (f:Fin m↪Fin n)
    (hf:∀ i j, f i<f j ↔ i<j) (I J:Finset (Fin m)) :
    shuffleSign (I.map f) (J.map f)=shuffleSign I J := by
  unfold shuffleSign
  congr 1
  have h : ((I.map f).product (J.map f)).filter (fun p=>p.2<p.1)=
      ((I.product J).filter (fun p=>p.2<p.1)).map (f.prodMap f) := by
    ext p
    obtain ⟨a,b⟩:=p
    rw [Finset.mem_filter,Finset.mem_map]
    constructor
    · intro hh
      obtain ⟨hi,hj⟩:=Finset.mem_product.mp hh.1
      obtain ⟨i,hi',hei⟩:=Finset.mem_map.mp hi
      obtain ⟨j,hj',hej⟩:=Finset.mem_map.mp hj
      have hlt:=hh.2
      change b<a at hlt
      change f i=a at hei
      change f j=b at hej
      subst a; subst b
      exact ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi',hj'⟩,(hf j i).mp hlt⟩,rfl⟩
    · rintro ⟨⟨i,j⟩,hp,he⟩
      change (f i,f j)=(a,b) at he
      cases he
      obtain ⟨hp,hlt⟩:=Finset.mem_filter.mp hp
      obtain ⟨hi,hj⟩:=Finset.mem_product.mp hp
      exact ⟨Finset.mem_product.mpr ⟨Finset.mem_map.mpr ⟨i,hi,rfl⟩,Finset.mem_map.mpr ⟨j,hj,rfl⟩⟩,(hf j i).mpr hlt⟩
  rw [h,Finset.card_map]

theorem shuffleSign_left_right (I:Finset (Fin d)) (J:Finset (Fin e)) :
    shuffleSign (I.map (Fin.castAddEmb e)) (J.map (Fin.natAddEmb d))=1 := by
  unfold shuffleSign
  have h:((I.map (Fin.castAddEmb e)).product (J.map (Fin.natAddEmb d))).filter (fun p=>p.2<p.1)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,hlt⟩:=Finset.mem_filter.mp hp
    obtain ⟨hI,hJ⟩:=Finset.mem_product.mp hp
    obtain ⟨i,hi,heI⟩:=Finset.mem_map.mp hI
    obtain ⟨j,hj,heJ⟩:=Finset.mem_map.mp hJ
    rw [← heI,← heJ] at hlt
    change d+j.val < i.val at hlt
    omega
  rw [h,Finset.card_empty,pow_zero]

theorem shuffleSign_right_left (I:Finset (Fin d)) (J:Finset (Fin e)) :
    shuffleSign (J.map (Fin.natAddEmb d)) (I.map (Fin.castAddEmb e))=(-1:ℂ)^(J.card*I.card) := by
  rw [shuffleSign_swap _ _ (blockMap_disjoint I J).symm,shuffleSign_left_right,mul_one,Finset.card_map,Finset.card_map]

theorem shuffleSign_blockUnion (I K:Finset (Fin d)) (J L:Finset (Fin e)) :
    shuffleSign (blockUnion I J) (blockUnion K L)=
      shuffleSign I K*shuffleSign J L*(-1:ℂ)^(J.card*K.card) := by
  unfold blockUnion
  rw [shuffleSign_union_left _ _ _ (blockMap_disjoint I J),
    shuffleSign_union_right _ _ _ (blockMap_disjoint K L),
    shuffleSign_union_right _ _ _ (blockMap_disjoint K L),
    shuffleSign_left_right,shuffleSign_right_left]
  rw [shuffleSign_map_order (Fin.castAddEmb e) (fun i j=>by rfl),
    shuffleSign_map_order (Fin.natAddEmb d) (fun i j=>by
      change d+i.val<d+j.val ↔ i.val<j.val
      omega)]
  ring

end
end YangEvenCuts
