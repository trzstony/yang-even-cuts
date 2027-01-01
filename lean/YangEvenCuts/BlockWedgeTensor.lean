import YangEvenCuts.BlockFockTensor

namespace YangEvenCuts
open scoped BigOperators
section
variable {d e:ℕ}

theorem blockUnion_eq_iff (I K:Finset (Fin d)) (J L:Finset (Fin e)) :
    blockUnion I J=blockUnion K L ↔ I=K ∧ J=L := by
  constructor
  · intro h
    have hl:=congrArg blockLeft h
    have hr:=congrArg blockRight h
    rw [blockLeft_union,blockLeft_union] at hl
    rw [blockRight_union,blockRight_union] at hr
    exact ⟨hl,hr⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem wedgeKernel_blockUnion (I K S:Finset (Fin d)) (J L T:Finset (Fin e)) :
    wedgeKernel (blockUnion I J) (blockUnion K L) (blockUnion S T)=
      wedgeKernel I K S*wedgeKernel J L T*(-1:ℂ)^(J.card*K.card) := by
  unfold wedgeKernel
  simp only [blockUnion_disjoint_iff,blockUnion_union,blockUnion_eq_iff]
  by_cases hi:Disjoint I K ∧ I∪K=S <;> by_cases hj:Disjoint J L ∧ J∪L=T
  · rw [if_pos ⟨⟨hi.1,hj.1⟩,⟨hi.2,hj.2⟩⟩,if_pos hi,if_pos hj,shuffleSign_blockUnion]
  · rw [if_pos hi,if_neg hj,if_neg (fun h=>hj ⟨h.1.2,h.2.2⟩)]
    ring
  · rw [if_neg hi,if_pos hj,if_neg (fun h=>hi ⟨h.1.1,h.2.1⟩)]
    ring
  · rw [if_neg hi,if_neg hj,if_neg (fun h=>hi ⟨h.1.1,h.2.1⟩)]
    ring

theorem even_sign_mul (m n:ℕ) (h:Even m) : (-1:ℂ)^(m*n)=1 := by
  obtain ⟨k,hk⟩:=h
  rw [hk,← two_mul,mul_assoc,pow_mul]
  norm_num

theorem blockWedge_even (x z:Reused.Fk (Fin d)) (y w:Reused.Fk (Fin e))
    (hy:IsEvenFock y) :
    wedgeFock (blockTensor x y) (blockTensor z w)=blockTensor (wedgeFock x z) (wedgeFock y w) := by
  ext U
  rw [← blockUnion_split U]
  rw [blockTensor_apply,wedgeFock_apply,wedgeFock_apply,wedgeFock_apply]
  let S:=blockLeft U
  let T:=blockRight U
  change (∑ A:Finset (Fin (d+e)),∑ B:Finset (Fin (d+e)),wedgeKernel A B (blockUnion S T)*
    blockTensor x y A*blockTensor z w B)=
    (∑ I:Finset (Fin d),∑ K:Finset (Fin d),wedgeKernel I K S*x I*z K)*
    (∑ J:Finset (Fin e),∑ L:Finset (Fin e),wedgeKernel J L T*y J*w L)
  have he : (∑ A:Finset (Fin (d+e)),∑ B:Finset (Fin (d+e)),wedgeKernel A B (blockUnion S T)*
    blockTensor x y A*blockTensor z w B)=
      ∑ P:Finset (Fin d)×Finset (Fin e),∑ Q:Finset (Fin d)×Finset (Fin e),
        wedgeKernel P.1 Q.1 S*x P.1*z Q.1*(wedgeKernel P.2 Q.2 T*y P.2*w Q.2) := by
    apply Fintype.sum_equiv (blockSetEquiv d e)
    intro A
    apply Fintype.sum_equiv (blockSetEquiv d e)
    intro B
    change wedgeKernel A B (blockUnion S T)*blockTensor x y A*blockTensor z w B=
      wedgeKernel (blockLeft A) (blockLeft B) S*x (blockLeft A)*z (blockLeft B)*
        (wedgeKernel (blockRight A) (blockRight B) T*y (blockRight A)*w (blockRight B))
    rw [← blockUnion_split A,← blockUnion_split B]
    simp only [blockLeft_union,blockRight_union,blockTensor_apply,wedgeKernel_blockUnion]
    by_cases hJ:Even (blockRight A).card
    · rw [even_sign_mul _ _ hJ]
      ring
    · rw [hy _ hJ]
      ring
  rw [he]
  calc
    _ = ∑ I:Finset (Fin d),∑ K:Finset (Fin d),∑ J:Finset (Fin e),∑ L:Finset (Fin e),
      wedgeKernel I K S*x I*z K*(wedgeKernel J L T*y J*w L) := by
      simp only [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro I hI
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [← Finset.mul_sum,← Finset.sum_mul]

end
end YangEvenCuts
