import YangEvenCuts.WickAuxNorm
import YangEvenCuts.WickOmegaMass

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem physicalAnn_singleton_order (i:Fin d) :
    physicalOrderedAnn ({i}:Finset (Fin d)).sort=Reused.ann i := by
  simp [physicalOrderedAnn]

theorem physicalAnn_singleton_band_mass (a:ℕ) (x:Reused.Fk (Fin d)) (hx:FockDegreeLE a x) :
    (∑ i:Fin d,‖Reused.ann i x‖^2)≤(a:ℝ)*‖x‖^2 := by
  classical
  have he (i:Fin d) : ‖Reused.ann i x‖^2=∑ S:Finset (Fin d),if i∈S then ‖x S‖^2 else 0 := by
    rw [←physicalAnn_singleton_order i,physicalAnn_mass]
    simp
  simp only [he]
  rw [Finset.sum_comm,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Finset.filter_mem_eq_inter,Finset.univ_inter]
  by_cases h:S.card≤a
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  · rw [hx S (by omega),norm_zero,zero_pow (by norm_num : 2≠0),mul_zero,mul_zero]

theorem physicalAnn_singleton_support (a:ℕ) (x:Reused.Fk (Fin d)) (hx:FockDegreeLE a x) (i:Fin d) :
    FockDegreeLE a (Reused.ann i x) := by
  rw [←physicalAnn_singleton_order i]
  exact physicalOrderedAnn_support _ a x hx

theorem physicalAnn_double_band_mass (a:ℕ) (x:Reused.Fk (Fin d)) (hx:FockDegreeLE a x) :
    (∑ i:Fin d,∑ j:Fin d,‖Reused.ann j (Reused.ann i x)‖^2)≤(a:ℝ)^2*‖x‖^2 := by
  calc
    _ ≤ ∑ i:Fin d,(a:ℝ)*‖Reused.ann i x‖^2:=by
      apply Finset.sum_le_sum
      intro i _
      exact physicalAnn_singleton_band_mass a _ (physicalAnn_singleton_support a x hx i)
    _ ≤ _:=by rw [←Finset.mul_sum,pow_two,mul_assoc]; exact mul_le_mul_of_nonneg_left (physicalAnn_singleton_band_mass a x hx) (by positivity)

end
end YangEvenCuts
