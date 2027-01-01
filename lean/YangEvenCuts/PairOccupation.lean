import YangEvenCuts.PhysicalAnnMass
import YangEvenCuts.PairedEmbedding

namespace YangEvenCuts
open scoped BigOperators
section
variable {n:ℕ}

def occupiedPlanes (S:Finset (Fin (2*n))) : Finset (Fin n) :=
  Finset.univ.filter (fun i=>evenCoord i∈S ∧ oddCoord i∈S)

theorem occupiedPlanes_card (S:Finset (Fin (2*n))) :
    2*(occupiedPlanes S).card≤S.card := by
  rw [←pairCoords_card]
  apply Finset.card_le_card
  intro i hi
  rcases Finset.mem_union.mp hi with h|h
  · obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hp).2.1
  · obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hp).2.2

theorem pairCoords_singleton_sort (i:Fin n) :
    (pairCoords {i}).sort=[evenCoord i,oddCoord i] := by
  have h:evenCoord i<oddCoord i:=by simp [Fin.lt_def,evenCoord,oddCoord]
  simp only [pairCoords,Finset.image_singleton,Finset.singleton_union]
  rw [Finset.sort_insert]
  · simp
  · intro x hx
    have he:x=oddCoord i:=Finset.mem_singleton.mp hx; simpa [he] using h.le
  · simpa using even_ne_odd i i

theorem physicalPair_mass (i:Fin n) (x:PlaneFock n) :
    ‖Reused.ann (oddCoord i) (Reused.ann (evenCoord i) x)‖^2 =
      ∑ S:Finset (Fin (2*n)),if evenCoord i∈S ∧ oddCoord i∈S then ‖x S‖^2 else 0 := by
  have h:=physicalAnn_mass (pairCoords {i}) x
  rw [pairCoords_singleton_sort] at h
  simp only [physicalOrderedAnn,one_mul,mul_apply_eq_comp] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro S _
  have he:pairCoords {i}⊆S ↔ evenCoord i∈S ∧ oddCoord i∈S:=by
    simp [pairCoords,Finset.insert_subset_iff]
  simp only [he]

theorem physicalPair_occupation_bound {k:ℕ} (x:Form (2*n) k) :
    (∑ i:Fin n,‖Reused.ann (oddCoord i) (Reused.ann (evenCoord i) (gradeEmbed x))‖^2)
      ≤(k:ℝ)/2*‖gradeEmbed x‖^2 := by
  classical
  simp only [physicalPair_mass]
  rw [Finset.sum_comm,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  change ((occupiedPlanes S).card:ℝ)*‖gradeEmbed x S‖^2≤_
  by_cases h:S.card=k
  · have hc:=occupiedPlanes_card S
    rw [h] at hc
    have hc':2*((occupiedPlanes S).card:ℝ)≤(k:ℝ):=by exact_mod_cast hc
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · rw [gradeEmbed_support x S h,norm_zero,zero_pow (by decide : 2≠0),mul_zero,mul_zero]

end
end YangEvenCuts
