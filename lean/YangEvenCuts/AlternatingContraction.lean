import YangEvenCuts.CopyContractionPowers
import YangEvenCuts.WedgeFockNorm
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {d:ℕ}

noncomputable def altCross (x y:Reused.Fk (Fin d)) (S T K L:Finset (Fin d)):ℂ:=
    removalPairSign K S T*removalPairSign L S T*x (K∪S)*x (L∪S)*y (K∪T)*y (L∪T)

theorem dividedCopyOne_norm_four (p j:ℕ) (x y:Reused.Fk (Fin d))
    (hx:∀ S,S.card≠p→x S=0)
    (hxr:∀ S,star (x S)=x S) (hyr:∀ S,star (y S)=y S) (hj:j≤p):
    ((‖dividedCopyOne j (tensorVec x y)‖^2:ℝ):ℂ)=
      ∑ S:Finset (Fin d),∑ T:Finset (Fin d),∑ K:Finset (Fin d),∑ L:Finset (Fin d),
        if (Disjoint K S∧Disjoint K T∧Disjoint L S∧Disjoint L T)∧K.card=j∧L.card=j
        then altCross x y S T K L else 0:=by
  have hcoeff:=dividedCopyOne_coeff p j (tensorVec x y) (copyOne_tensor_left p x y hx) hj
  rw [EuclideanSpace.norm_sq_eq,Complex.ofReal_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  rw [Complex.ofReal_pow,←Complex.mul_conj',←Complex.star_def,hcoeff S T,star_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro K hK
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro L hL
  unfold altCross
  by_cases hK1:Disjoint K S∧Disjoint K T∧K.card=j <;> by_cases hL1:Disjoint L S∧Disjoint L T∧L.card=j
  · rw [if_pos hK1,if_pos hL1,if_pos ⟨⟨hK1.1,hK1.2.1,hL1.1,hL1.2.1⟩,hK1.2.2,hL1.2.2⟩]
    change removalPairSign K S T*(x (K∪S)*y (K∪T))*star (removalPairSign L S T*(x (L∪S)*y (L∪T)))=_
    rw [star_mul,star_mul,removalPairSign_real,hxr,hyr]
    ring
  · rw [if_pos hK1,if_neg hL1,if_neg (fun H=>hL1 ⟨H.1.2.2.1,H.1.2.2.2,H.2.2⟩)]
    simp
  · rw [if_neg hK1,if_pos hL1,if_neg (fun H=>hK1 ⟨H.1.1,H.1.2.1,H.2.1⟩)]
    simp
  · rw [if_neg hK1,if_neg hL1,if_neg (fun H=>hK1 ⟨H.1.1,H.1.2.1,H.2.1⟩)]
    simp

theorem altCross_sign (x y:Reused.Fk (Fin d)) (q:ℕ) (hy:∀ S,S.card≠q→y S=0) (hq:Even q)
    (S T K L:Finset (Fin d))
    (h:Disjoint K S∧Disjoint K T∧Disjoint L S∧Disjoint L T) (hc:K.card=L.card):
    (-1:ℂ)^K.card*altCross x y S T K L=overlapFourTerm x y (S,T,K,L):=by
  unfold altCross overlapFourTerm
  simp only [Prod.fst,Prod.snd,←Finset.union_comm K S,←Finset.union_comm L S,←Finset.union_comm K T,←Finset.union_comm L T]
  by_cases H:(K∪T).card=q
  · have Hq: q=K.card+T.card:=by rw [←H,Finset.card_union_of_disjoint h.2.1]
    rw [even_sub_count_sign q K.card T.card hq Hq]
    have Hsign:removalPairSign K S T*removalPairSign L S T=removalPairSign S K L*removalPairSign T K L:=by
      simp only [removalPairSign_shuffle]
      rw [shuffleSign_swap K S h.1,shuffleSign_swap K T h.2.1,shuffleSign_swap L S h.2.2.1,shuffleSign_swap L T h.2.2.2,hc]
      have H1:(-1:ℂ)^(L.card*S.card)*(-1:ℂ)^(L.card*S.card)=1:=by rw [←mul_pow]; norm_num
      have H2:(-1:ℂ)^(L.card*T.card)*(-1:ℂ)^(L.card*T.card)=1:=by rw [←mul_pow]; norm_num
      calc _= ((-1:ℂ)^(L.card*S.card)*(-1:ℂ)^(L.card*S.card))*(((-1:ℂ)^(L.card*T.card)*(-1:ℂ)^(L.card*T.card)))*(shuffleSign S K*shuffleSign S L*(shuffleSign T K*shuffleSign T L)):=by ring
           _=_:=by rw [H1,H2,one_mul,one_mul]
    rw [Hsign]
    ring
  · rw [hy _ H]
    ring

theorem alternating_contraction_norm (x y:Reused.Fk (Fin d)) (p q:ℕ)
    (hx:∀ S,S.card≠p→x S=0) (hy:∀ S,S.card≠q→y S=0)
    (hxr:∀ S,star (x S)=x S) (hyr:∀ S,star (y S)=y S) (hq:Even q):
    ‖wedgeFock x y‖^2 =
      ∑ j∈Finset.range (p+1),(-1:ℝ)^j*‖dividedCopyOne j (tensorVec x y)‖^2:=by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_mul]
  have hsign (j:ℕ):(((-1:ℝ)^j:ℝ):ℂ)=(-1:ℂ)^j:=by push_cast; rfl
  simp_rw [hsign]
  rw [←wedgeOverlap_norm_eq (fun _=>1) (fun _=>by norm_num) x y p q hxr hyr hx hy hq,overlap_inner_four (fun _=>1) (fun _=>by norm_num) x y hxr]
  symm
  calc
    _=∑ j∈Finset.range (p+1),∑ S:Finset (Fin d),∑ T:Finset (Fin d),∑ K:Finset (Fin d),∑ L:Finset (Fin d),
        if (Disjoint K S∧Disjoint K T∧Disjoint L S∧Disjoint L T)∧K.card=j∧L.card=j
        then (-1:ℂ)^j*altCross x y S T K L else 0:=by
      apply Finset.sum_congr rfl
      intro j hj
      rw [dividedCopyOne_norm_four p j x y hx hxr hyr (by have HH:=Finset.mem_range.mp hj; omega)]
      simp only [Finset.mul_sum,mul_ite,mul_zero]
    _=∑ S:Finset (Fin d),∑ T:Finset (Fin d),∑ K:Finset (Fin d),∑ L:Finset (Fin d),∑ j∈Finset.range (p+1),
        if (Disjoint K S∧Disjoint K T∧Disjoint L S∧Disjoint L T)∧K.card=j∧L.card=j
        then (-1:ℂ)^j*altCross x y S T K L else 0:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro S hS
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro T hT
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro K hK
      rw [Finset.sum_comm]
    _=∑ r:FourSets (Fin d),if removalLabelsOK r then overlapFourTerm x y r else 0:=by
      simp only [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro S hS
      apply Finset.sum_congr rfl; intro T hT
      apply Finset.sum_congr rfl; intro K hK
      apply Finset.sum_congr rfl; intro L hL
      by_cases hd:Disjoint K S∧Disjoint K T∧Disjoint L S∧Disjoint L T
      · rw [if_pos (show removalLabelsOK (S,T,K,L) from ⟨hd.1.symm,hd.2.2.1.symm,hd.2.1.symm,hd.2.2.2.symm⟩)]
        have Hzero (H:K.card≠L.card∨p<K.card):overlapFourTerm x y (S,T,K,L)=0:=by
          by_cases H1:(K∪S).card=p
          · have H2:(L∪S).card≠p:=by
              rw [Finset.card_union_of_disjoint hd.1] at H1
              rw [Finset.card_union_of_disjoint hd.2.2.1]
              omega
            unfold overlapFourTerm
            rw [Finset.union_comm S L,hx _ H2]
            ring
          · unfold overlapFourTerm
            rw [Finset.union_comm S K,hx _ H1]
            ring
        by_cases Hsame:K.card=L.card
        · by_cases Hrange:K.card≤p
          · rw [Finset.sum_eq_single K.card,if_pos ⟨hd,rfl,Hsame.symm⟩]
            · exact altCross_sign x y q hy hq S T K L hd Hsame
            · intro j hj hne; rw [if_neg (by omega)]
            · intro hh; exact False.elim (hh (Finset.mem_range.mpr (by omega)))
          · rw [Hzero (Or.inr (by omega))]
            exact Finset.sum_eq_zero (fun j hj=>if_neg (by have H:=Finset.mem_range.mp hj; omega))
        · rw [Hzero (Or.inl Hsame)]
          exact Finset.sum_eq_zero (fun j hj=>if_neg (by omega))
      · have H':¬removalLabelsOK (S,T,K,L):=fun H=>hd ⟨H.1.symm,H.2.2.1.symm,H.2.1.symm,H.2.2.2.symm⟩
        rw [if_neg H']
        exact Finset.sum_eq_zero (fun j hj=>if_neg (fun H=>hd H.1))

end YangEvenCuts
