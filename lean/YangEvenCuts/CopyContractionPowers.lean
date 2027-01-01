import YangEvenCuts.PrimitiveGramIdentity
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {d:ℕ}

def CopyLeftLevel (p:ℕ) (x:CopyFock (Fin d)):Prop:=
  ∀ S T:Finset (Fin d),S.card≠p→x (S,T)=0

theorem copyOne_left_lower (x:CopyFock (Fin d)) (p:ℕ) (hx:CopyLeftLevel (p+1) x):
    CopyLeftLevel p (primitiveC d x):=by
  intro S T hS
  rw [primitiveC_sum,LinearMap.sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [copyAnn_apply]
  split_ifs with H
  · rw [hx _ _ (by rw [Finset.card_insert_of_notMem H.1]; omega),mul_zero]
  · rfl

theorem copyOne_left_zero (x:CopyFock (Fin d)) (hx:CopyLeftLevel 0 x):primitiveC d x=0:=by
  ext P
  obtain ⟨S,T⟩:=P
  rw [primitiveC_sum,LinearMap.sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
  change _=0
  apply Finset.sum_eq_zero
  intro i hi
  rw [copyAnn_apply]
  split_ifs with H
  · rw [hx _ _ (by rw [Finset.card_insert_of_notMem H.1]; omega),mul_zero]
  · rfl

theorem copyOne_pow_left_level (x:CopyFock (Fin d)) (p k:ℕ) (hx:CopyLeftLevel p x) (hk:k≤p):
    CopyLeftLevel (p-k) ((primitiveC d^k) x):=by
  induction k with
  | zero=>simpa only [pow_zero,one_apply_eq_self,Nat.sub_zero] using hx
  | succ k ih=>
    rw [pow_succ',mul_apply_eq_comp]
    have HH:=ih (by omega)
    rw [show p-k=p-(k+1)+1 by omega] at HH
    exact copyOne_left_lower _ _ HH

theorem copyOne_pow_left_zero (x:CopyFock (Fin d)) (p k:ℕ) (hx:CopyLeftLevel p x) (hk:p<k):
    (primitiveC d^k) x=0:=by
  obtain ⟨l,hl⟩:=Nat.exists_eq_add_of_le (show p+1≤k by omega)
  rw [show k=l+(p+1) by omega,pow_add,mul_apply_eq_comp,pow_succ',mul_apply_eq_comp]
  have H:=copyOne_pow_left_level x p p hx le_rfl
  rw [Nat.sub_self] at H
  rw [copyOne_left_zero _ H,map_zero]

theorem copyOne_tensor_left (p:ℕ) (f g:Reused.Fk (Fin d)) (hf:∀ S:Finset (Fin d),S.card≠p→f S=0):
    CopyLeftLevel p (tensorVec f g):=by
  intro S T h
  change f S*g T=0
  rw [hf S h,zero_mul]

noncomputable def dividedCopyOne (k:ℕ) (x:CopyFock (Fin d)):CopyFock (Fin d):=
  ((k.factorial:ℂ)⁻¹) • (primitiveC d^k) x

theorem dividedCopyOne_coeff (p k:ℕ) (x:CopyFock (Fin d)) (hx:CopyLeftLevel p x) (hk:k≤p)
    (S T:Finset (Fin d)):
    dividedCopyOne k x (S,T)=∑ K:Finset (Fin d),
      if Disjoint K S∧Disjoint K T∧K.card=k then removalPairSign K S T*x (K∪S,K∪T) else 0:=by
  by_cases hS:S.card=p-k
  · obtain ⟨N,hN⟩:=copyContraction_nilpotent (fun _ :Fin d=>1)
    have hm:(primitiveC d)^(N+p+1)=0:=by
      rw [show N+p+1=N+(p+1) by omega,pow_add,show primitiveC d^N=0 from hN,zero_mul]
    have HE:dividedCopyOne k x (S,T)=IsNilpotent.exp (primitiveC d) x (S,T):=by
      rw [IsNilpotent.exp_eq_sum hm,LinearMap.sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
      rw [Finset.sum_eq_single k]
      · rw [dividedCopyOne,LinearMap.smul_apply,←Rat.cast_smul_eq_qsmul ℂ,Rat.cast_inv,Rat.cast_natCast]
      · intro j hj hne
        simp only [LinearMap.smul_apply,PiLp.smul_apply]
        by_cases hjp:j≤p
        · rw [copyOne_pow_left_level x p j hx hjp S T (by omega),smul_zero]
        · rw [copyOne_pow_left_zero x p j hx (by omega)]
          simp
      · intro H
        exact False.elim (H (Finset.mem_range.mpr (by omega)))
    rw [HE]
    unfold primitiveC
    rw [copyContraction_exp_apply]
    apply Finset.sum_congr rfl
    intro K hK
    by_cases hd:Disjoint K S∧Disjoint K T
    · rw [if_pos hd]
      by_cases hKc:K.card=k
      · rw [if_pos ⟨hd.1,hd.2,hKc⟩,fockWeight_const,Complex.ofReal_one,one_pow,one_mul]
      · rw [if_neg (fun H=>hKc H.2.2),hx _ _ (by rw [Finset.card_union_of_disjoint hd.1,hS]; omega),mul_zero]
    · rw [if_neg hd,if_neg (fun H=>hd ⟨H.1,H.2.1⟩)]
  · rw [dividedCopyOne,PiLp.smul_apply,copyOne_pow_left_level x p k hx hk S T hS,smul_zero]
    symm
    apply Finset.sum_eq_zero
    intro K hK
    split_ifs with H
    · rw [hx _ _ (by rw [Finset.card_union_of_disjoint H.1,H.2.2]; omega),mul_zero]
    · rfl

end YangEvenCuts
