import YangEvenCuts.Foundations

/-! Inversion signs are multiplicative over disjoint unions, hence
satisfy the cocycle identity for three disjoint lists. -/
namespace YangEvenCuts
open scoped BigOperators

theorem shuffleSign_union_left {d:ℕ} (I J K:Finset (Fin d)) (h:Disjoint I J) :
    shuffleSign (I∪J) K=shuffleSign I K*shuffleSign J K := by
  classical
  unfold shuffleSign
  have he : (I∪J).product K=I.product K∪J.product K := by ext p; simp [Finset.mem_product]
  rw [he,Finset.filter_union,Finset.card_union_of_disjoint,pow_add]
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact Finset.disjoint_left.mp h (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1

theorem shuffleSign_union_right {d:ℕ} (I J K:Finset (Fin d)) (h:Disjoint J K) :
    shuffleSign I (J∪K)=shuffleSign I J*shuffleSign I K := by
  classical
  unfold shuffleSign
  have he : I.product (J∪K)=I.product J∪I.product K := by ext p; simp [Finset.mem_product]
  rw [he,Finset.filter_union,Finset.card_union_of_disjoint,pow_add]
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact Finset.disjoint_left.mp h (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2

theorem shuffleSign_cocycle {d:ℕ} (I J K:Finset (Fin d)) (hIJ:Disjoint I J) (hJK:Disjoint J K) :
    shuffleSign I J*shuffleSign (I∪J) K=shuffleSign J K*shuffleSign I (J∪K) := by
  rw [shuffleSign_union_left I J K hIJ,shuffleSign_union_right I J K hJK]
  ring

theorem shuffleSign_sq {d:ℕ} (I J:Finset (Fin d)) : shuffleSign I J*shuffleSign I J=1 := by
  unfold shuffleSign
  rw [← pow_add,← two_mul,pow_mul]
  norm_num

theorem shuffleSign_swap_mul {d:ℕ} (I J:Finset (Fin d)) (h:Disjoint I J) :
    shuffleSign I J*shuffleSign J I=(-1:ℂ)^(I.card*J.card) := by
  classical
  let A := (I.product J).filter (fun ij => ij.2 < ij.1)
  let B := (J.product I).filter (fun ij => ij.2 < ij.1)
  let C := (I.product J).filter (fun ij => ¬ (ij.2 < ij.1))
  have hBC : B.card=C.card := by
    have hm : B.map (Equiv.prodComm (Fin d) (Fin d)).toEmbedding=C := by
      ext p
      constructor
      · intro hp
        obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
        rcases Finset.mem_filter.mp hq with ⟨hq,hlt⟩
        rcases Finset.mem_product.mp hq with ⟨h1,h2⟩
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_product.mpr ⟨h2,h1⟩,not_lt_of_ge hlt.le⟩
      · intro hp
        rcases Finset.mem_filter.mp hp with ⟨hp,hn⟩
        rcases Finset.mem_product.mp hp with ⟨h1,h2⟩
        have hne : p.1≠p.2 := by intro he; exact Finset.disjoint_left.mp h h1 (he.symm ▸ h2)
        have hl : p.1<p.2 := lt_of_le_of_ne (le_of_not_gt hn) hne
        exact Finset.mem_map.mpr ⟨(p.2,p.1),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2,h1⟩,hl⟩,by cases p; rfl⟩
    rw [← hm,Finset.card_map]
  have hc : A.card+C.card=I.card*J.card := by
    dsimp [A,C]
    rw [Finset.card_filter_add_card_filter_not,Finset.card_product]
  unfold shuffleSign
  rw [← pow_add]
  congr 1
  change A.card+B.card=_
  omega

theorem shuffleSign_swap {d:ℕ} (I J:Finset (Fin d)) (h:Disjoint I J) :
    shuffleSign I J=(-1:ℂ)^(I.card*J.card)*shuffleSign J I := by
  rw [← shuffleSign_swap_mul I J h,mul_assoc,shuffleSign_sq,mul_one]

end YangEvenCuts
