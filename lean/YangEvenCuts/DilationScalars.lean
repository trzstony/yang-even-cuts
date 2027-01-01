import YangEvenCuts.TriangleWeights
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic

namespace YangEvenCuts
open scoped Matrix

noncomputable def dilationG (u:ℝ) := Real.sqrt (1+u^2)
noncomputable def dilationH (v:ℝ) := Real.sqrt (1+v^2)
noncomputable def dilationXi (u v:ℝ) := (1-u*v)/(u+v)

theorem dilationG_pos (u:ℝ) : 0<dilationG u := Real.sqrt_pos.2 (by positivity)
theorem dilationG_sq (u:ℝ) : dilationG u^2=1+u^2 := Real.sq_sqrt (by positivity)
theorem dilationH_pos (v:ℝ) : 0<dilationH v := Real.sqrt_pos.2 (by positivity)
theorem dilationH_sq (v:ℝ) : dilationH v^2=1+v^2 := Real.sq_sqrt (by positivity)

theorem dilationXi_identity (u v:ℝ) (hu:0<u) (hv:0<v) :
    1+(dilationXi u v)^2=(dilationG u*dilationH v)^2/(u+v)^2 := by
  unfold dilationXi
  rw [mul_pow,dilationG_sq,dilationH_sq]
  field_simp
  ring

theorem dilationXi_weight (u v:ℝ) (hu:0<u) (hv:0<v) :
    (u+v)/(dilationG u*dilationH v)=(Real.sqrt (1+(dilationXi u v)^2))⁻¹ := by
  have hg := dilationG_pos u
  have hh := dilationH_pos v
  have hT : 0<u+v := by positivity
  have he : Real.sqrt (1+(dilationXi u v)^2)=dilationG u*dilationH v/(u+v) := by
    rw [dilationXi_identity u v hu hv,← div_pow,Real.sqrt_sq (by positivity)]
  rw [he,inv_div]

/-- Exact two-coordinate triangular-rotation decomposition in the
empty/doubly occupied sector. -/
theorem dilation_block_factorization (u v:ℝ) (hu:0<u) (hv:0<v) :
    (!![1, (u+v)⁻¹; -u, 1-u/(u+v)] : Matrix (Fin 2) (Fin 2) ℝ) =
    (dilationG u)⁻¹ •
      (!![1,u; -u,1] : Matrix (Fin 2) (Fin 2) ℝ) *
      (!![dilationG u, dilationXi u v/dilationG u; 0,(dilationG u)⁻¹] :
        Matrix (Fin 2) (Fin 2) ℝ) := by
  have hg := dilationG_pos u
  have hs := dilationG_sq u
  have hT : 0<u+v := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,dilationXi] <;>
    field_simp [hg.ne',hT.ne'] <;>
    try rw [hs]
    <;> ring

theorem dilation_rotation_orthogonal (u:ℝ) :
    let O : Matrix (Fin 2) (Fin 2) ℝ :=
      (dilationG u)⁻¹ • !![1,u;-u,1]
    Oᵀ * O=1 := by
  dsimp
  have hg := dilationG_pos u
  have hs := dilationG_sq u
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,Matrix.transpose_apply,Matrix.one_apply] <;>
    field_simp [hg.ne'] <;> nlinarith only [hs]

/-- For the triangle parameters at fractions a,b,c, the three squared
lengths a(1-a), b(1-b), c(1-c) satisfy the required strict triangle inequalities. -/
theorem fraction_triangle_sq (a b c:ℝ) (ha:0<a) (hb:0<b) (hc:0<c) (hs:a+b+c=1) :
    0<a*(1-a)+b*(1-b)-c*(1-c) ∧
    0<b*(1-b)+c*(1-c)-a*(1-a) ∧
    0<a*(1-a)+c*(1-c)-b*(1-b) ∧
    4*(a*(1-a))*(b*(1-b))-(a*(1-a)+b*(1-b)-c*(1-c))^2=4*a*b*c := by
  have hc' : c=1-a-b := by linarith
  have e₁ : a*(1-a)+b*(1-b)-c*(1-c)=2*a*b := by rw [hc']; ring
  have e₂ : b*(1-b)+c*(1-c)-a*(1-a)=2*b*c := by rw [hc']; ring
  have e₃ : a*(1-a)+c*(1-c)-b*(1-b)=2*a*c := by rw [hc']; ring
  refine ⟨by rw [e₁]; positivity,by rw [e₂]; positivity,by rw [e₃]; positivity,?_⟩
  rw [e₁]
  rw [hc']; ring

end YangEvenCuts
