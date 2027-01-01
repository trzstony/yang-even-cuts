import YangEvenCuts.TwoCopyOccupation
import Mathlib.Data.Finset.NoncommProd

namespace YangEvenCuts
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem commute_localRotation (A C:EndOp E) (h₁:Commute A C) (h₂:Commute A (star C)) (u:ℝ) :
    Commute A (localRotation C u) := by
  unfold localRotation
  exact ((Commute.one_right _).add_right
    (((h₁.mul_right h₂).add_right (h₂.mul_right h₁)).smul_right _)).add_right
    ((h₁.sub_right h₂).smul_right _)

theorem commute_localDilation (A C:EndOp E) (h₁:Commute A C) (h₂:Commute A (star C)) (g:ℝ) :
    Commute A (localDilation C g) := by
  unfold localDilation
  exact ((Commute.one_right _).add_right ((h₁.mul_right h₂).smul_right _)).add_right
    ((h₂.mul_right h₁).smul_right _)

theorem localRotation_commute (A B:EndOp E)
    (h₁:Commute A B) (h₂:Commute A (star B)) (h₃:Commute (star A) B)
    (h₄:Commute (star A) (star B)) (u v:ℝ) :
    Commute (localRotation A u) (localRotation B v) := by
  exact (commute_localRotation (localRotation B v) A
    (commute_localRotation A B h₁ h₂ v).symm
    (commute_localRotation (star A) B h₃ h₄ v).symm u).symm

theorem localDilation_commute (A B:EndOp E)
    (h₁:Commute A B) (h₂:Commute A (star B)) (h₃:Commute (star A) B)
    (h₄:Commute (star A) (star B)) (u v:ℝ) :
    Commute (localDilation A u) (localDilation B v) := by
  exact (commute_localDilation (localDilation B v) A
    (commute_localDilation A B h₁ h₂ v).symm
    (commute_localDilation (star A) B h₃ h₄ v).symm u).symm

theorem localRotation_dilation_commute (A B:EndOp E)
    (h₁:Commute A B) (h₂:Commute A (star B)) (h₃:Commute (star A) B)
    (h₄:Commute (star A) (star B)) (u v:ℝ) :
    Commute (localRotation A u) (localDilation B v) := by
  exact (commute_localRotation (localDilation B v) A
    (commute_localDilation A B h₁ h₂ v).symm
    (commute_localDilation (star A) B h₃ h₄ v).symm u).symm

theorem noncommProd_star_mul_one {ι:Type*} [DecidableEq ι] (s:Finset ι) (f:ι→EndOp E)
    (hc:(s:Set ι).Pairwise (fun i j => Commute (f i) (f j))) (hf:∀ i∈s,star (f i)*f i=1) :
    star (s.noncommProd f hc)*s.noncommProd f hc=1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi,star_mul]
    have he : star (f i)*f i=1 := hf i (Finset.mem_insert_self _ _)
    rw [mul_assoc,← mul_assoc (star (f i)),he,one_mul]
    exact ih (hc.mono (fun _=>Finset.mem_insert_of_mem)) (fun j hj=>hf j (Finset.mem_insert_of_mem hj))

theorem star_mul_one_norm (U:EndOp E) (h:star U*U=1) (x:E) : ‖U x‖=‖x‖ := by
  have hh : (Inner.inner ℂ (U x) (U x)).re=(Inner.inner ℂ x x).re := by
    rw [← LinearMap.adjoint_inner_right,← LinearMap.star_eq_adjoint,← mul_apply_eq_comp,h,one_apply_eq_self]
  rw [show (Inner.inner ℂ (U x) (U x)).re=‖U x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _,
      show (Inner.inner ℂ x x).re=‖x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _] at hh
  exact le_antisymm (le_of_sq_le_sq hh.le (norm_nonneg _)) (le_of_sq_le_sq hh.ge (norm_nonneg _))

end
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]

noncomputable def copyRot (u:ι→ℝ) (s:Finset ι) : CopyOp ι :=
  s.noncommProd (fun i=>localRotation (copyAnn i) (u i)) (by
    intro i hi j hj hij
    exact localRotation_commute _ _ (copyAnn_comm i j) (copyAnn_cre_comm i j hij)
      (copyCre_ann_comm i j hij) (copyCre_comm i j) _ _)

theorem copyRot_norm (u:ι→ℝ) (s:Finset ι) (x:CopyFock ι) : ‖copyRot u s x‖=‖x‖ := by
  apply star_mul_one_norm
  unfold copyRot
  apply noncommProd_star_mul_one
  intro i _
  exact localRotation_star_mul _ (copyAnn_sq i) (copyAnn_triple i) _

end
end YangEvenCuts
