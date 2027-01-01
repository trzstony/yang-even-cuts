import YangEvenCuts.InverseGraphNormal
import YangEvenCuts.InverseGraphRecurrence
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {n:ℕ}

def inversePlaneOf (i:Fin (2*n)):Fin n:=⟨i.val/2,by omega⟩

theorem inverseCoord_cases (i:Fin (2*n)):
    i=evenCoord (inversePlaneOf i)∨i=oddCoord (inversePlaneOf i):=by
  by_cases h:i.val%2=0
  · left; apply Fin.ext; unfold evenCoord inversePlaneOf; simp; omega
  · right; apply Fin.ext; unfold oddCoord inversePlaneOf; simp; omega

theorem inverse_pairIndex_eq (p:Fin n) (i j:Fin (2*n)) (h:i< j):
    pairIndex (singletonIndex p)=twoIndex i j h.ne ↔ i=evenCoord p ∧ j=oddCoord p:=by
  constructor
  · intro H
    have H':({evenCoord p,oddCoord p}:Finset (Fin (2*n)))={i,j}:=by
      have HH:=congrArg Subtype.val H
      simpa [pairIndex,singletonIndex,pairCoords,Finset.pair_comm,twoIndex] using HH
    have hi:i=evenCoord p∨i=oddCoord p:=by
      have HH:i∈({evenCoord p,oddCoord p}:Finset (Fin (2*n))):=by rw [H']; simp
      simpa only [Finset.mem_insert,Finset.mem_singleton] using HH
    have hj:j=evenCoord p∨j=oddCoord p:=by
      have HH:j∈({evenCoord p,oddCoord p}:Finset (Fin (2*n))):=by rw [H']; simp
      simpa only [Finset.mem_insert,Finset.mem_singleton] using HH
    rcases hi with hi|hi <;> rcases hj with hj|hj
    · subst i j; exact False.elim (lt_irrefl _ h)
    · exact ⟨hi,hj⟩
    · subst i j; exfalso; change 2*p.val+1<2*p.val at h; omega
    · subst i j; exact False.elim (lt_irrefl _ h)
  · rintro ⟨rfl,rfl⟩
    apply Subtype.ext
    simp [pairIndex,singletonIndex,pairCoords,twoIndex]

theorem inversePairForm_increasing (b:Fin n→ℝ) (i j:Fin (2*n)) (h:i< j):
    skewOfForm (inversePairForm b) i j=
      ∑ p:Fin n,if i=evenCoord p∧j=oddCoord p then (b p:ℂ) else 0:=by
  rw [skewOfForm,dif_pos h,inversePairForm_coeff]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [inverse_pairIndex_eq p i j h]

theorem inversePairForm_even_row (b:Fin n→ℝ) (p:Fin n) (j:Fin (2*n)) (h:evenCoord p< j):
    skewOfForm (inversePairForm b) (evenCoord p) j=
      if j=oddCoord p then (b p:ℂ) else 0:=by
  rw [inversePairForm_increasing b _ _ h,Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    rw [if_neg (fun H=>hq ((evenCoord_injective n H.1).symm))]
  · simp

theorem inversePairForm_odd_row (b:Fin n→ℝ) (p:Fin n) (j:Fin (2*n)) (h:oddCoord p< j):
    skewOfForm (inversePairForm b) (oddCoord p) j=0:=by
  rw [inversePairForm_increasing b _ _ h]
  exact Finset.sum_eq_zero (fun q _=>if_neg (fun H=>even_ne_odd q p H.1.symm))

theorem inverseGraph_odd_min_zero (b:Fin n→ℝ) (K:Fin (2*n)→Fin (2*n)→ℂ) (f:PlaneFock n)
    (hK:∀ i,(Reused.ann i+∑ j,K i j • Reused.cre j : MajoranaOp (2*n)) f=0)
    (hform:∀ i j,K i j= -skewOfForm (inversePairForm b) i j)
    (S:Finset (Fin (2*n))) (hS:S.Nonempty) (p:Fin n) (hm:S.min' hS=oddCoord p):
    f S=0:=by
  rw [inverseGraph_min_recurrence K f hK S hS,hm]
  rw [Finset.sum_eq_zero]
  · simp
  · intro j hj
    have hmin:=Finset.min'_le S j (Finset.mem_of_mem_erase hj)
    rw [hm] at hmin
    have hlt:oddCoord p< j:=lt_of_le_of_ne hmin (Finset.ne_of_mem_erase hj).symm
    rw [hform,inversePairForm_odd_row b p j hlt]
    simp

theorem inverseGraph_even_min (b:Fin n→ℝ) (K:Fin (2*n)→Fin (2*n)→ℂ) (f:PlaneFock n)
    (hK:∀ i,(Reused.ann i+∑ j,K i j • Reused.cre j : MajoranaOp (2*n)) f=0)
    (hform:∀ i j,K i j= -skewOfForm (inversePairForm b) i j)
    (S:Finset (Fin (2*n))) (hS:S.Nonempty) (p:Fin n) (hm:S.min' hS=evenCoord p):
    f S=if oddCoord p∈S then (b p:ℂ)*f ((S.erase (evenCoord p)).erase (oddCoord p)) else 0:=by
  rw [inverseGraph_min_recurrence K f hK S hS,hm]
  by_cases hodd:oddCoord p∈S
  · have hj:oddCoord p∈S.erase (evenCoord p):=Finset.mem_erase.mpr ⟨(even_ne_odd p p).symm,hodd⟩
    rw [if_pos hodd,Finset.sum_eq_single (oddCoord p)]
    · have hlt:evenCoord p< oddCoord p:=by change 2*p.val<2*p.val+1; omega
      have hsign:Reused.sg (oddCoord p) (S.erase (evenCoord p))=1:=by
        unfold Reused.sg
        have he:((S.erase (evenCoord p)).filter (fun j=>j< oddCoord p))=∅:=by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro j hj
          obtain ⟨hj,hlt'⟩:=Finset.mem_filter.mp hj
          have hmin:=Finset.min'_le S j (Finset.mem_of_mem_erase hj)
          rw [hm] at hmin
          have hne:=Finset.ne_of_mem_erase hj
          have hv:j.val≠(evenCoord p).val:=fun H=>hne (Fin.ext H)
          change 2*p.val≤j.val at hmin
          change j.val<2*p.val+1 at hlt'
          change j.val≠2*p.val at hv
          omega
        rw [he,Finset.card_empty,pow_zero]
      rw [hform,inversePairForm_even_row b p _ hlt,if_pos rfl,hsign]
      ring
    · intro j hj hjne
      have hmin:=Finset.min'_le S j (Finset.mem_of_mem_erase hj)
      rw [hm] at hmin
      have hlt:evenCoord p< j:=lt_of_le_of_ne hmin (Finset.ne_of_mem_erase hj).symm
      rw [hform,inversePairForm_even_row b p _ hlt,if_neg hjne]
      simp
    · intro hj'; exact (hj' hj).elim
  · rw [if_neg hodd,Finset.sum_eq_zero]
    · simp
    · intro j hj
      have hmin:=Finset.min'_le S j (Finset.mem_of_mem_erase hj)
      rw [hm] at hmin
      have hlt:evenCoord p< j:=lt_of_le_of_ne hmin (Finset.ne_of_mem_erase hj).symm
      have hne:j≠oddCoord p:=fun H=>hodd (H ▸ Finset.mem_of_mem_erase hj)
      rw [hform,inversePairForm_even_row b p _ hlt,if_neg hne]
      simp

end YangEvenCuts
