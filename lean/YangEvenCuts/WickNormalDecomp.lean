import YangEvenCuts.WickNormalSupport

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

def NormalPair (d a:ℕ):= {P:Finset (Fin d)×Finset (Fin d)//P.1.card+P.2.card=a}

def normalOfPair (d a:ℕ) (P:NormalPair d a) :
    (Σ h:Fin (a+1),DetIndex d h.val×DetIndex d (a-h.val)) :=
  ⟨⟨P.val.1.card,by have :=P.property; omega⟩,
    ⟨⟨P.val.1,rfl⟩,⟨P.val.2,by change P.val.2.card=a-P.val.1.card; have :=P.property; omega⟩⟩⟩

def normalIndexPair (d a:ℕ) (I:DetIndex (d+d) a) : NormalPair d a :=
  ⟨(blockLeft I.val,blockRight I.val),by rw [←blockUnion_card,blockUnion_split,I.property]⟩

def normalIndexEquiv (d a:ℕ) :
    DetIndex (d+d) a ≃ (Σ h:Fin (a+1),DetIndex d h.val×DetIndex d (a-h.val)) where
  toFun I := normalOfPair d a (normalIndexPair d a I)
  invFun P := ⟨blockUnion P.2.1.val P.2.2.val,by
    rw [blockUnion_card,P.2.1.property,P.2.2.property]
    have h:=P.1.isLt
    omega⟩
  left_inv I := by
    apply Subtype.ext
    exact blockUnion_split _
  right_inv P := by
    obtain ⟨h,I,K⟩:=P
    let Q:NormalPair d a:=⟨(I.val,K.val),by rw [I.property,K.property]; have :=h.isLt; omega⟩
    have hv:(blockUnion I.val K.val).card=a:=by rw [blockUnion_card]; exact Q.property
    have hp:normalIndexPair d a ⟨blockUnion I.val K.val,hv⟩=Q:=by
      apply Subtype.ext
      exact Prod.ext (blockLeft_union _ _) (blockRight_union _ _)
    change normalOfPair d a (normalIndexPair d a ⟨blockUnion I.val K.val,hv⟩)=_
    rw [hp]
    obtain ⟨I,hi⟩:=I
    obtain ⟨K,hk⟩:=K
    obtain ⟨n,hn⟩:=h
    change I.card=n at hi
    subst n
    rfl

noncomputable def normalCoeff {a:ℕ} (v:Form (d+d) a) (h:Fin (a+1)) :
    DetIndex d h.val×DetIndex d (a-h.val)→ℂ :=
  fun P=>v ((normalIndexEquiv d a).symm ⟨h,P⟩)

set_option maxHeartbeats 1000000 in
theorem wickFock_normal_decomp {a:ℕ} (v:Form (d+d) a) :
    wickFock 0 (gradeEmbed v)=∑ h:Fin (a+1),normalComponent (normalCoeff v h) := by
  rw [wickFock_grade 0 v,wickOnForm]
  have he:(∑ I:DetIndex (d+d) a,v I • wickWord 0 I.val.sort)=
      ∑ P:(Σ h:Fin (a+1),DetIndex d h.val×DetIndex d (a-h.val)),
        normalCoeff v P.1 P.2 • normalBlockOp P.2.1.val P.2.2.val := by
    symm
    apply Fintype.sum_equiv (normalIndexEquiv d a).symm
    intro P
    have h : ((normalIndexEquiv d a).symm P).val = blockUnion P.2.1.val P.2.2.val := rfl
    rw [h,wickWord_normal_block]
    rfl
  rw [he,Fintype.sum_sigma]
  rfl

end
end YangEvenCuts
