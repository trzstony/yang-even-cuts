import YangEvenCuts.NormalizedContraction
import YangEvenCuts.VolumeHessian

/-! Pair-occupation Gram operator in conjugated coordinates. Eigenforms
in the manuscript's coordinates are the coefficientwise conjugates of
the orthonormal eigenvectors of this positive operator. -/
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {n:ℕ}
local notation "P" => HilbertForm (2*n) 2

noncomputable def conjugatePair (w:P) : Form (2*n) 2 := fun i => star (w i)

theorem conjugatePair_add (v w:P) : conjugatePair (v+w)=conjugatePair v+conjugatePair w := by
  funext i
  simp [conjugatePair,PiLp.add_apply]

theorem conjugatePair_smul (c:ℂ) (w:P) :
    conjugatePair (c • w)=star c • conjugatePair w := by
  funext i
  simp [conjugatePair,PiLp.smul_apply,smul_eq_mul]

theorem conjugatePair_norm (w:P) : normSq (conjugatePair w)=‖w‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [normSq,conjugatePair]

noncomputable def pairImage (R:ℝ) (x:PlaneFock n) : P →ₗ[ℂ] PlaneFock n where
  toFun w := normalizedLower R (conjugatePair w) x
  map_add' v w := by rw [conjugatePair_add,normalizedLower_add,LinearMap.add_apply]
  map_smul' c w := by rw [conjugatePair_smul,normalizedLower_smul,star_star,LinearMap.smul_apply,RingHom.id_apply]

noncomputable def pairGram (R:ℝ) (x:PlaneFock n) : EndOp P :=
  (LinearMap.adjoint (pairImage R x)).comp (pairImage R x)

theorem pairGram_symmetric (R:ℝ) (x:PlaneFock n) : (pairGram R x).IsSymmetric := by
  intro v w
  unfold pairGram
  simp only [LinearMap.comp_apply,LinearMap.adjoint_inner_left,LinearMap.adjoint_inner_right]

theorem pairGram_inner (R:ℝ) (x:PlaneFock n) (v w:P) :
    Inner.inner ℂ v (pairGram R x w)=Inner.inner ℂ (pairImage R x v) (pairImage R x w) := by
  simp [pairGram,LinearMap.adjoint_inner_right]

theorem pairGram_quad (R:ℝ) (x:PlaneFock n) (w:P) :
    (Inner.inner ℂ w (pairGram R x w)).re=‖normalizedLower R (conjugatePair w) x‖^2 := by
  rw [pairGram_inner]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) _

theorem pairGram_eigen_nonneg (R:ℝ) (x:PlaneFock n) (w:P) (val:ℝ) (hw:‖w‖=1)
    (he:pairGram R x w=(val:ℂ) • w) : 0≤val := by
  have h := pairGram_quad R x w
  have hs : Inner.inner ℂ w w=1 := by
    rw [inner_self_eq_norm_sq_to_K,hw]
    norm_num
  rw [he,inner_smul_right,hs,mul_one,Complex.ofReal_re] at h
  rw [h]
  positivity

theorem pairGram_eigen_norm (R:ℝ) (x:PlaneFock n) (w:P) (val:ℝ) (hw:‖w‖=1)
    (he:pairGram R x w=(val:ℂ) • w) :
    ‖normalizedLower R (conjugatePair w) x‖=Real.sqrt val := by
  have h := pairGram_quad R x w
  have hs : Inner.inner ℂ w w=1 := by
    rw [inner_self_eq_norm_sq_to_K,hw]
    norm_num
  rw [he,inner_smul_right,hs,mul_one,Complex.ofReal_re] at h
  rw [h,Real.sqrt_sq (norm_nonneg _)]

theorem pairGram_eigen_orthogonal_images (R:ℝ) (x:PlaneFock n) (v w:P) (val:ℝ)
    (hvw:Inner.inner ℂ v w=0) (he:pairGram R x w=(val:ℂ) • w) :
    Inner.inner ℂ (normalizedLower R (conjugatePair v) x) (normalizedLower R (conjugatePair w) x)=0 := by
  change Inner.inner ℂ (pairImage R x v) (pairImage R x w)=0
  rw [← pairGram_inner,he,inner_smul_right,hvw,mul_zero]
end
end YangEvenCuts
