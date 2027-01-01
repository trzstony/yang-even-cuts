import YangEvenCuts.SectorPairedEqualityNumeric
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 650000
variable {n r s:ℕ}

noncomputable def sectorExtend (x:PairedForm n r) (I:Finset (Fin n)):ℂ:=
  if h:I.card=r then x ⟨I,h⟩ else 0

theorem sectorExtend_at (x:PairedForm n r) (I:DetIndex n r):sectorExtend x I.val=x I:=by
  unfold sectorExtend
  rw [dif_pos I.property]

theorem sectorNormSq_extend (x:PairedForm n r):
    sectorNormSq Finset.univ r (sectorExtend x)=normSq x:=by
  unfold sectorNormSq normSq
  symm
  apply Finset.sum_bij (fun I _=>I.val)
  · intro I hI
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,I.property⟩
  · intro I _ J _ h
    exact Subtype.ext h
  · intro I hI
    exact ⟨⟨I,(Finset.mem_powersetCard.mp hI).2⟩,Finset.mem_univ _,rfl⟩
  · intro I hI
    rw [sectorExtend_at]

theorem sectorMul_pairedMul (x:PairedForm n r) (y:PairedForm n s) (K:DetIndex n (r+s)):
    sectorMul r (sectorExtend x) (sectorExtend y) K.val=pairedMul x y K:=by
  classical
  let P : DetIndex n r × DetIndex n s → Prop := fun p => Disjoint p.1.val p.2.val ∧ p.1.val ∪ p.2.val=K.val
  let F : DetIndex n r × DetIndex n s → ℂ := fun p=>if P p then x p.1*y p.2 else 0
  have hsum:pairedMul x y K=∑ p:IntoCut K,x p.val.1*y p.val.2:=by
    calc
      _=∑ p,F p:=(Fintype.sum_prod_type F).symm
      _=∑ p:IntoCut K,F p.val:=by
        have ht:=Fintype.sum_subtype_add_sum_subtype P F
        have hz:(∑ p:{p // ¬P p},F p.val)=0:=by apply Finset.sum_eq_zero; intro p hp; exact if_neg p.property
        rw [hz,add_zero] at ht
        exact ht.symm
      _=_:=by apply Finset.sum_congr rfl; intro p hp; exact if_pos p.property
  rw [hsum]
  have hcut:(∑ p:IntoCut K,x p.val.1*y p.val.2)=
      ∑ I:CutsOf K,sectorExtend x I.val*sectorExtend y (K.val\I.val):=by
    apply Fintype.sum_equiv (intoCutEquiv K)
    intro p
    change x p.val.1*y p.val.2=sectorExtend x p.val.1.val*sectorExtend y (K.val\p.val.1.val)
    have hh:K.val\p.val.1.val=p.val.2.val:=by
      calc
        _=(p.val.1.val ∪ p.val.2.val)\p.val.1.val:=congrArg (fun T=>T\p.val.1.val) p.property.2.symm
        _=_:=split_sdiff ⟨p.val,p.property.1⟩
    rw [hh,sectorExtend_at,sectorExtend_at]
  rw [hcut]
  unfold sectorMul
  symm
  apply Finset.sum_bij (fun I _=>I.val)
  · intro I hI; exact I.property
  · intro I _ J _ h; exact Subtype.ext h
  · intro I hI; exact ⟨⟨I,hI⟩,Finset.mem_univ _,rfl⟩
  · intro I hI; rfl

theorem sector_paired_bound_actual (x:PairedForm n r) (y:PairedForm n s) (t:ℕ) (hn:n=r+s+t):
    normSq (pairedMul x y)≤yang r s t*normSq x*normSq y:=by
  have H:=sector_paired_bound (Finset.univ:Finset (Fin n)) r s t (by simpa using hn) (sectorExtend x) (sectorExtend y)
  rw [sectorNormSq_extend,sectorNormSq_extend] at H
  have he:sectorNormSq Finset.univ (r+s) (sectorMul r (sectorExtend x) (sectorExtend y))=normSq (pairedMul x y):=by
    rw [←sectorNormSq_extend]
    apply sectorNormSq_eq
    intro I hI
    let K:DetIndex n (r+s):=⟨I,(Finset.mem_powersetCard.mp hI).2⟩
    change sectorMul r (sectorExtend x) (sectorExtend y) K.val=sectorExtend (pairedMul x y) K.val
    rw [sectorExtend_at,sectorMul_pairedMul]
  rw [he] at H
  exact H

end YangEvenCuts
