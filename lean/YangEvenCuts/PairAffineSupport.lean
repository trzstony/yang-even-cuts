import YangEvenCuts.PairOccupationFrame
import YangEvenCuts.PairCommutatorNorm
import YangEvenCuts.TwoFormGradeOperators

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n k:ℕ}

theorem pairAffine_sum_bound {ι:Type*} (S:Finset ι) (f:ι→ℂ) :
    ‖∑ i∈S,f i‖^2≤(S.card:ℝ)*∑ i∈S,‖f i‖^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) S (fun _=>1) (fun i=>‖f i‖)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans h

theorem lowerPlane_support (j:Fin n) (v:Form (2*n) k) (S:Finset (Fin (2*n)))
    (h:S.card+2≠k) : lowerPlane j (gradeEmbed v) S=0 := by
  exact pair_ann_grade_support (evenCoord j) (oddCoord j) v S h

theorem lowerPlane_vacancy (j:Fin n) (x:PlaneFock n) (S:Finset (Fin (2*n)))
    (h:¬(evenCoord j∉S ∧ oddCoord j∉S)) : lowerPlane j x S=0 := by
  rw [lowerPlane_apply]
  unfold pairRemoval removal
  by_cases ho:oddCoord j∈S
  · simp [ho]
  · rw [if_neg ho]
    have he:evenCoord j∈S:=by by_contra hh; exact h ⟨hh,ho⟩
    simp [he]

theorem upperPlane_occupancy (j:Fin n) (x:PlaneFock n) (S:Finset (Fin (2*n)))
    (h:¬(evenCoord j∈S ∧ oddCoord j∈S)) : (star (lowerPlane j)) x S=0 := by
  rw [lowerPlane_star_apply]
  unfold pairCreation creation
  by_cases he:evenCoord j∈S
  · rw [if_pos he]
    have ho:oddCoord j∉S:=fun ho=>h ⟨he,ho⟩
    simp [ho]
  · simp [he]

theorem upperPlane_support (j:Fin n) (v:Form (2*n) k) (S:Finset (Fin (2*n)))
    (h:S.card≠k+2) : (star (lowerPlane j)) (gradeEmbed v) S=0 := by
  rw [lowerPlane_star_apply]
  unfold pairCreation creation
  by_cases he:evenCoord j∈S
  · rw [if_pos he]
    by_cases ho:oddCoord j∈S.erase (evenCoord j)
    · rw [if_pos ho]
      have hc:((S.erase (evenCoord j)).erase (oddCoord j)).card≠k:=by
        rw [Finset.card_erase_of_mem ho,Finset.card_erase_of_mem he]
        have hh:=Finset.card_pos.mpr ⟨_,ho⟩
        rw [Finset.card_erase_of_mem he] at hh
        omega
      dsimp only
      rw [gradeEmbed_support v _ hc,mul_zero,mul_zero]
    · simp [ho]
  · simp [he]

def vacantPlanes (S:Finset (Fin (2*n))) : Finset (Fin n) :=
    Finset.univ.filter (fun i=> evenCoord i∉S ∧ oddCoord i∉S)

theorem vacantPlanes_card (S:Finset (Fin (2*n))) :
    2*(vacantPlanes S).card+S.card≤2*n := by
  classical
  have he:vacantPlanes S=occupiedPlanes Sᶜ:=by
    ext i; simp [vacantPlanes,occupiedPlanes]
  rw [he]
  have h:=occupiedPlanes_card Sᶜ
  rw [Finset.card_compl,Fintype.card_fin] at h
  have hS:S.card≤2*n:=by simpa using Finset.card_le_univ S
  omega
end
end YangEvenCuts
