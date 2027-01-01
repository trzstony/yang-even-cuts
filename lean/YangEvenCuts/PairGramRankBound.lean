import YangEvenCuts.PairGramOperator
import YangEvenCuts.QuantitativeRankTwo

namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {n:ℕ}
local notation "P" => HilbertForm (2*n) 2

theorem pairNorm_conjugatePair (v:P) : pairNorm (conjugatePair v)=‖v‖ := by
  unfold pairNorm
  rw [conjugatePair_norm,Real.sqrt_sq (norm_nonneg _)]

theorem eigen_scaled_form_small (R u:ℝ) (hu:0<u) (x:PlaneFock n) (v:P) (val:ℝ)
    (hv:‖v‖=1) (he:pairGram R x v=(val:ℂ) • v)
    (hval:(10000/u)^2<val) :
    let w := (((Real.sqrt val)⁻¹:ℝ):ℂ) • conjugatePair v
    pairNorm w≤u/10000 ∧ ‖normalizedLower R w x‖=1 := by
  have hp : 0<val := lt_of_le_of_lt (sq_nonneg _) hval
  have hs : 0<Real.sqrt val := Real.sqrt_pos.2 hp
  have hs' : 10000/u≤Real.sqrt val := by
    apply le_of_sq_le_sq _ hs.le
    rw [Real.sq_sqrt hp.le]
    exact hval.le
  change pairNorm ((((Real.sqrt val)⁻¹:ℝ):ℂ) • conjugatePair v) ≤ u/10000 ∧
    ‖normalizedLower R ((((Real.sqrt val)⁻¹:ℝ):ℂ) • conjugatePair v) x‖=1
  constructor
  · rw [pairNorm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hs.le),
      pairNorm_conjugatePair,hv,mul_one]
    have hh : (Real.sqrt val)⁻¹≤(10000/u)⁻¹ :=
      inv_anti₀ (by positivity : 0<10000/u) hs'
    exact hh.trans (by rw [inv_div])
  · rw [normalizedLower_smul,Complex.star_def,Complex.conj_ofReal,LinearMap.smul_apply,
      norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hs.le),
      pairGram_eigen_norm R x v val hv he,inv_mul_cancel₀ hs.ne']

theorem pairGram_two_eigenvalues (R u:ℝ) (hR:0<R) (hu:0<u) (hRu:u≤8*Real.sqrt R)
    (x:PlaneFock n) (hx:‖x‖=1)
    (herr:∀ w:Form (2*n) 2, ‖centeredQuad (normalizedLower R w) x‖≤
      32/u*pairNorm w*‖normalizedLower R w x‖+640/u^2*(pairNorm w)^2)
    (v w:P) (val₁ val₂:ℝ) (hv:‖v‖=1) (hw:‖w‖=1)
    (hvw:Inner.inner ℂ v w=0)
    (he₁:pairGram R x v=(val₁:ℂ) • v) (he₂:pairGram R x w=(val₂:ℂ) • w) :
    min val₁ val₂≤(10000/u)^2 := by
  by_contra! hbad
  have hv₁ : (10000/u)^2<val₁ := hbad.trans_le (min_le_left _ _)
  have hv₂ : (10000/u)^2<val₂ := hbad.trans_le (min_le_right _ _)
  let f := (((Real.sqrt val₁)⁻¹:ℝ):ℂ) • conjugatePair v
  let g := (((Real.sqrt val₂)⁻¹:ℝ):ℂ) • conjugatePair w
  have hf : pairNorm f≤u/10000 ∧ ‖normalizedLower R f x‖=1 :=
    eigen_scaled_form_small R u hu x v val₁ hv he₁ hv₁
  have hg : pairNorm g≤u/10000 ∧ ‖normalizedLower R g x‖=1 :=
    eigen_scaled_form_small R u hu x w val₂ hw he₂ hv₂
  have hfg : Inner.inner ℂ (normalizedLower R f x) (normalizedLower R g x)=0 := by
    change Inner.inner ℂ (normalizedLower R ((((Real.sqrt val₁)⁻¹:ℝ):ℂ) • conjugatePair v) x)
      (normalizedLower R ((((Real.sqrt val₂)⁻¹:ℝ):ℂ) • conjugatePair w) x)=0
    rw [normalizedLower_smul,normalizedLower_smul,LinearMap.smul_apply,LinearMap.smul_apply,
      inner_smul_left,inner_smul_right,pairGram_eigen_orthogonal_images R x v w val₂ hvw he₂]
    simp
  exact rankTwo_small_forms_impossible R u hR hu hRu x hx herr f g hf.1 hg.1 hf.2 hg.2 hfg

/-- All eigenvalues except the first (in descending order) are bounded.
Multiplicity is counted, so this includes a degenerate largest eigenvalue. -/
theorem pairGram_second_eigenvalue (R u:ℝ) (hR:0<R) (hu:0<u) (hRu:u≤8*Real.sqrt R)
    (x:PlaneFock n) (hx:‖x‖=1)
    (herr:∀ w:Form (2*n) 2, ‖centeredQuad (normalizedLower R w) x‖≤
      32/u*pairNorm w*‖normalizedLower R w x‖+640/u^2*(pairNorm w)^2)
    (i:Fin (Module.finrank ℂ P)) (hi : 0 < i.val) :
    (pairGram_symmetric R x).eigenvalues rfl i≤(10000/u)^2 := by
  let h := pairGram_symmetric R x
  let b := h.eigenvectorBasis rfl
  let v := h.eigenvalues rfl
  let j : Fin (Module.finrank ℂ P) := ⟨0,by omega⟩
  have hj : j≠i := by intro he; have hh := congrArg Fin.val he; dsimp [j] at hh; omega
  have hjle : j ≤ i := Nat.zero_le _
  have hmono : v i≤v j := h.eigenvalues_antitone rfl hjle
  have hb := pairGram_two_eigenvalues R u hR hu hRu x hx herr (b j) (b i) (v j) (v i)
    (b.orthonormal.norm_eq_one j) (b.orthonormal.norm_eq_one i)
    (b.orthonormal.inner_eq_zero hj)
    (h.apply_eigenvectorBasis rfl j) (h.apply_eigenvectorBasis rfl i)
  rw [min_eq_right hmono] at hb
  exact hb
end
end YangEvenCuts
