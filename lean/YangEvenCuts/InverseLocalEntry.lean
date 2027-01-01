import YangEvenCuts.InverseLocalOccupancy
import YangEvenCuts.PhysicalGaussian
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {n:ℕ}

/-- The local coefficient before division by g. -/
noncomputable def inverseLocalEntry (A B p:ℝ) (S T:Finset Bool):ℂ:=
  (B:ℂ)^T.card*((if T=∅ ∧ S=Finset.univ then (A:ℂ)^2*(Real.sqrt p:ℂ) else 0)+
    (if S=T then (Real.sqrt (1-p):ℂ) else 0))

theorem inverseLocalEntry_global (A B:ℝ) (p:Fin n→ℝ) (S T:Finset (Fin (2*n))):
    wedgeFock (fockD (fun _=>A) (inversePairedProduct p)) (fockD (fun _=>B) (fockDelta T)) S=
      ∑ I:Finset (Fin n),if Disjoint (pairCoords I) T ∧ pairCoords I∪T=S
        then (B:ℂ)^T.card*(A:ℂ)^(2*I.card)*(inversePairedCoeff p I:ℂ) else 0:=by
  unfold inversePairedProduct
  simp only [map_sum,map_smul,wedgeFock_sum_left,wedgeFock_smul_left,wedgeFock_smul_right,fockD_delta,
    WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,fockWeight_const,pairCoords_card]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  rw [wedgeFock_delta_delta]
  by_cases h:Disjoint (pairCoords I) T
  · rw [ite_eq_left h,inversePlaneSign I T h,one_smul,fockDelta_apply]
    by_cases hS:pairCoords I∪T=S
    · rw [ite_eq_left hS.symm,ite_eq_left ⟨h,hS⟩]; ring
    · rw [ite_eq_right (Ne.symm hS),ite_eq_right (fun he=>hS he.2)]; ring
  · rw [ite_eq_right h,ite_eq_right (fun he=>h he.1)]; simp

theorem inverseLocalEntry_condition (I:Finset (Fin n)) (S T:Finset (Fin (2*n))):
    Disjoint (pairCoords I) T ∧ pairCoords I∪T=S ↔
      (∀ i∈I,inverseOcc T i=∅ ∧ inverseOcc S i=Finset.univ) ∧
      (∀ i∈Iᶜ,inverseOcc S i=inverseOcc T i):=by
  constructor
  · rintro ⟨hd,he⟩
    have H:= (inverseOcc_disjoint _ _).1 hd
    constructor
    · intro i hi
      have hh:=H i
      rw [inverseOcc_pair,ite_eq_left hi] at hh
      have ht:inverseOcc T i=∅:=Finset.eq_empty_iff_forall_notMem.mpr (fun j hj=>Finset.disjoint_left.mp hh (Finset.mem_univ j) hj)
      refine ⟨ht,?_⟩
      rw [←he,inverseOcc_union,inverseOcc_pair,ite_eq_left hi,ht,Finset.union_empty]
    · intro i hi
      have hn:=Finset.mem_compl.mp hi
      rw [←he,inverseOcc_union,inverseOcc_pair,ite_eq_right hn,Finset.empty_union]
  · rintro ⟨h1,h0⟩
    constructor
    · apply (inverseOcc_disjoint _ _).2
      intro i
      by_cases hi:i∈I
      · rw [inverseOcc_pair,ite_eq_left hi,(h1 i hi).1]; simp
      · rw [inverseOcc_pair,ite_eq_right hi]; simp
    · apply inverseOcc_injective
      funext i
      rw [inverseOcc_union,inverseOcc_pair]
      by_cases hi:i∈I
      · rw [ite_eq_left hi,(h1 i hi).1,(h1 i hi).2,Finset.union_empty]
      · rw [ite_eq_right hi,Finset.empty_union,h0 i (Finset.mem_compl.mpr hi)]

theorem inverseLocalEntry_prod (A B:ℝ) (p:Fin n→ℝ) (S T:Finset (Fin (2*n))):
    wedgeFock (fockD (fun _=>A) (inversePairedProduct p)) (fockD (fun _=>B) (fockDelta T)) S=
      ∏ i:Fin n,inverseLocalEntry A B (p i) (inverseOcc S i) (inverseOcc T i):=by
  rw [inverseLocalEntry_global]
  unfold inverseLocalEntry
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,←inverseOcc_card,Fintype.prod_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  by_cases h:(∀ i∈I,inverseOcc T i=∅ ∧ inverseOcc S i=Finset.univ) ∧ (∀ i∈Iᶜ,inverseOcc S i=inverseOcc T i)
  · rw [ite_eq_left ((inverseLocalEntry_condition I S T).2 h)]
    rw [Finset.prod_congr rfl (fun i hi=>ite_eq_left (h.1 i hi)),Finset.prod_congr rfl (fun i hi=>ite_eq_left (h.2 i hi))]
    rw [Finset.prod_mul_distrib,Finset.prod_const,←pow_mul,show (2:ℕ)*I.card=2*I.card from rfl]
    unfold inversePairedCoeff
    push_cast
    ring
  · rw [ite_eq_right (fun H=>h ((inverseLocalEntry_condition I S T).1 H))]
    rw [not_and_or] at h
    rcases h with h|h
    · push_neg at h
      obtain ⟨i,hi,hn⟩:=h
      have hn':¬(inverseOcc T i=∅ ∧ inverseOcc S i=Finset.univ):=by tauto
      rw [Finset.prod_eq_zero hi (ite_eq_right hn'),zero_mul,mul_zero]
    · push_neg at h
      obtain ⟨i,hi,hn⟩:=h
      rw [Finset.prod_eq_zero hi (ite_eq_right hn),mul_zero,mul_zero]

end YangEvenCuts
