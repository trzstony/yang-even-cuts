import YangEvenCuts.MajoranaCharacters
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.Basic

namespace YangEvenCuts
open scoped BigOperators Matrix
section
variable {d:ℕ}
abbrev MajoranaMatrix (d:ℕ) := Matrix (Finset (Fin d)) (Finset (Fin d)) ℂ

noncomputable def majoranaMatrix (S:Finset (Fin (d+d))) : MajoranaMatrix d :=
  coordMatrix (majoranaMonomial S)

theorem majoranaMatrix_orthogonality (S T:Finset (Fin (d+d))) :
    Matrix.trace ((majoranaMatrix S)ᴴ*majoranaMatrix T)=if S=T then (2:ℂ)^d else 0 := by
  rw [majoranaMatrix,majoranaMatrix,← coordMatrix_star,← coordMatrix_mul]
  change majoranaTrace (star (majoranaMonomial S)*majoranaMonomial T)=_
  by_cases h:S=T
  · subst T; simpa using majoranaTrace_diagonal S
  · rw [if_neg h,majoranaTrace_orthogonal _ _ h]

noncomputable def majoranaCoeffTrace (S:Finset (Fin (d+d))) : MajoranaMatrix d→ₗ[ℂ] ℂ :=
  { toFun:=fun A=>Matrix.trace ((majoranaMatrix S)ᴴ*A)
    map_add' A B:=by simp [mul_add,Matrix.trace_add]
    map_smul' c A:=by simp [mul_smul_comm,Matrix.trace_smul] }

theorem majoranaCoeffTrace_apply (S:Finset (Fin (d+d))) (A:MajoranaMatrix d) :
    majoranaCoeffTrace S A=Matrix.trace ((majoranaMatrix S)ᴴ*A):=rfl

theorem majoranaMatrix_independent : LinearIndependent ℂ (majoranaMatrix (d:=d)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc S
  have h:=congrArg (majoranaCoeffTrace S) hc
  rw [map_sum,map_zero] at h
  simp only [map_smul,majoranaCoeffTrace_apply,majoranaMatrix_orthogonality,smul_eq_mul,mul_ite,mul_zero] at h
  rw [Finset.sum_eq_single S] at h
  · have h' : c S*(2:ℂ)^d=0:=by simpa using h
    exact (mul_eq_zero.mp h').resolve_right (pow_ne_zero _ (by norm_num))
  · intro T _ hn; simp [Ne.symm hn]
  · simp

theorem majoranaMatrix_card :
    Fintype.card (Finset (Fin (d+d)))=Module.finrank ℂ (MajoranaMatrix d) := by
  rw [Module.finrank_matrix]
  simp [Fintype.card_finset,pow_add]

noncomputable def majoranaMatrixBasis (d:ℕ) : Module.Basis (Finset (Fin (d+d))) ℂ (MajoranaMatrix d) :=
  basisOfLinearIndependentOfCardEqFinrank majoranaMatrix_independent majoranaMatrix_card

theorem majoranaMatrixBasis_apply (S:Finset (Fin (d+d))) :
    majoranaMatrixBasis d S=majoranaMatrix S := by
  unfold majoranaMatrixBasis
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) S

theorem majoranaMatrix_expansion (A:MajoranaMatrix d) :
    A=∑ S:Finset (Fin (d+d)),(((2:ℂ)^d)⁻¹ * majoranaCoeffTrace S A) • majoranaMatrix S := by
  let B:=majoranaMatrixBasis d
  have hB:∀ S,B S=majoranaMatrix S:=majoranaMatrixBasis_apply
  have hsum:=B.sum_repr A
  have hcoef (S:Finset (Fin (d+d))) : (((2:ℂ)^d)⁻¹*majoranaCoeffTrace S A)=B.repr A S:=by
    have h:=congrArg (majoranaCoeffTrace S) hsum
    rw [map_sum] at h
    simp only [map_smul,hB,majoranaCoeffTrace_apply,majoranaMatrix_orthogonality,smul_eq_mul,mul_ite,mul_zero] at h
    rw [Finset.sum_eq_single S] at h
    · have h' : B.repr A S*(2:ℂ)^d=majoranaCoeffTrace S A:=by simpa [majoranaCoeffTrace_apply] using h
      rw [← h']
      field_simp
    · intro T _ hn; simp [Ne.symm hn]
    · simp
  simp_rw [hcoef,← hB]
  exact hsum.symm

end
end YangEvenCuts
