import YangEvenCuts.InverseGraphNormal
import YangEvenCuts.PairedPowers
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {n:ℕ}

noncomputable def inversePairedMonomial (z:Fin n→ℝ) (j:ℕ):PairedForm n j:=
  fun I=>∏ i∈I.val,(z i:ℂ)

theorem inversePairedMonomial_mul (z:Fin n→ℝ) (i j:ℕ) (a b:ℂ):
    pairedMul (a • inversePairedMonomial z i) (b • inversePairedMonomial z j)=
      (((i+j).choose i:ℂ)*(a*b)) • inversePairedMonomial z (i+j):=by
  funext K
  have h:=pairedMul_const a b K
  unfold pairedMul at h ⊢
  change (∑ I:DetIndex n i,∑ J:DetIndex n j,if Disjoint I.val J.val ∧ I.val∪J.val=K.val then
      (a*inversePairedMonomial z i I)*(b*inversePairedMonomial z j J) else 0)=
      ((i+j).choose i:ℂ)*(a*b)*inversePairedMonomial z (i+j) K
  rw [←h,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro I hI
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro J hJ
  split_ifs with hh
  · unfold inversePairedMonomial
    rw [←hh.2,Finset.prod_union hh.1]
    ring
  · simp

theorem inversePairForm_eq_monomial (z:Fin n→ℝ):
    inversePairForm z=embedPaired (inversePairedMonomial z 1):=by
  funext I
  rw [inversePairForm_coeff]
  unfold embedPaired
  have hsing:Function.Bijective (singletonIndex (d:=n)):=⟨singletonIndex_injective n,singletonIndex_surjective n⟩
  let e:=Equiv.ofBijective (singletonIndex (d:=n)) hsing
  apply Fintype.sum_equiv e _ _
  intro p
  change (if pairIndex (singletonIndex p)=I then (z p:ℂ) else 0)=_
  simp [e,inversePairedMonomial,singletonIndex]
  split_ifs <;> simp_all

theorem inversePairForm_twoPower (z:Fin n→ℝ) (j:ℕ):
    twoPower (inversePairForm z) j=embedPaired ((j.factorial:ℂ) • inversePairedMonomial z j):=by
  induction j with
  | zero =>
    funext K
    let I:DetIndex n 0:=⟨∅,Finset.card_empty⟩
    have hK:pairIndex I=K:=by
      apply Subtype.ext
      have hK':K.val=∅:=Finset.card_eq_zero.mp K.property
      simp [I,pairIndex,pairCoords,hK']
    rw [←hK,embedPaired_at]
    simp [twoPower,inversePairedMonomial,I]
  | succ j ih =>
    change regrade (by omega :2*j+2=2*(j+1)) (wedge (twoPower (inversePairForm z) j) (inversePairForm z))=_
    rw [ih,inversePairForm_eq_monomial,show inversePairedMonomial z 1=(1:ℂ) • inversePairedMonomial z 1 by simp,wedge_embedded,
      inversePairedMonomial_mul]
    congr 1
    simp [Nat.choose_symm (by omega : j≤j+1),Nat.factorial_succ,Nat.cast_mul,mul_comm]

end YangEvenCuts
