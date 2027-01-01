import YangEvenCuts.RealConjugation
import YangEvenCuts.AnalyticRankOne

/-! The analytic concentration argument on an arbitrary real Hilbert
space with an exact real spectral exponential family. -/
namespace YangEvenCuts
open scoped InnerProductSpace Matrix
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem realMatrix_isSymmetric (b:OrthonormalBasis ι ℝ E) (S:E→ₗ[ℝ] E)
    (hS:S.IsSymmetric) : (Matrix.toEuclideanLin (realMatrix b S)).IsSymmetric := by
  intro x y
  rw [realMatrix_apply,realMatrix_apply]
  rw [← b.repr.apply_symm_apply y,← b.repr.apply_symm_apply x]
  simp only [LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.symm_apply_apply]
  exact hS _ _

theorem realMatrix_gap (b:OrthonormalBasis ι ℝ E) (S:E→ₗ[ℝ] E) (ξ:E)
    (hgap:∀ x:E, ⟪ξ,x⟫_ℝ=0 → ⟪x,S x⟫_ℝ≤‖x‖^2/2)
    (x:EuclideanSpace ℝ ι) (hx:⟪b.repr ξ,x⟫_ℝ=0) :
    ⟪x,Matrix.toEuclideanLin (realMatrix b S) x⟫_ℝ≤‖x‖^2/2 := by
  have h := hgap (b.repr.symm x) (by rw [← b.repr.inner_map_map ξ (b.repr.symm x),b.repr.apply_symm_apply]; exact hx)
  rw [realMatrix_apply,← b.repr.symm.inner_map_map x (b.repr (S (b.repr.symm x))),
    b.repr.symm_apply_apply,← b.repr.symm.norm_map]
  exact h

theorem real_spectral_concentration (b:OrthonormalBasis ι ℝ E) (d:ι→ℝ)
    (P:ℝ→E→ₗ[ℝ] E) (hP:∀ u i, P u (b i)=Real.exp (u*d i) • b i)
    (hPs:∀ u,(P u).IsSymmetric)
    (S:E→ₗ[ℝ] E) (ξ:E) (hξ:‖ξ‖=1) (hS:S.IsSymmetric) (htop:S ξ=ξ)
    (hgap:∀ x:E, ⟪ξ,x⟫_ℝ=0 → ⟪x,S x⟫_ℝ≤‖x‖^2/2)
    (hSbound:∀ x:E, ‖S x‖≤‖x‖)
    (a C:ℝ) (ha:0<a) (hC:1≤C)
    (h:∀ u∈Set.Icc 0 a,∀ x:E,‖P u (S x)‖≤C*‖P u x‖)
    (u:ℝ) (hu:|u|≤narrowRadius a C/(16*Real.exp 1)) :
    ‖P u ξ‖*‖P (-u) ξ‖≤2 := by
  let M := realMatrix b S
  let v := b.repr ξ
  let vc := complexOfRealVec v
  have hvc : ‖vc‖=1 := by rw [complexOfRealVec_norm,b.repr.norm_map,hξ]
  have hMs : (complexified M).IsSymmetric := complexified_symmetric _ (realMatrix_isSymmetric b S hS)
  have hMv : Matrix.toEuclideanLin M v=(1:ℝ) • v := by
    rw [realMatrix_apply,LinearIsometryEquiv.symm_apply_apply,htop,one_smul]
  have htopc : complexified M vc=vc := by
    simpa using complexified_real_eigenvector M v 1 hMv
  have hgapc := complexified_gap M v (realMatrix_gap b S ξ hgap)
  have h0 (x:EuclideanSpace ℂ ι) : ‖complexified M x‖≤‖x‖ := by
    simpa using complexified_bound M 1 (by norm_num)
      (fun y => by rw [realMatrix_norm,← b.repr.symm.norm_map y,one_mul]; exact hSbound _) x
  have hstrip (r:ℝ) (hr:|r|≤a) (x:EuclideanSpace ℂ ι) :
      ‖Matrix.toEuclideanLin (complexSandwich (M.map Complex.ofReal) d r) x‖≤C*‖x‖ :=
    complex_sandwich_real_coord_bound b d P hP S C (by linarith) r
      (real_weighted_conjugation b d P hP hPs S hS a C ha.le (by linarith) h r hr) x
  have hh := rank_projection_exp_product (M.map Complex.ofReal) d a C ha hC vc hvc hMs htopc hgapc hstrip h0 u hu
  have he (t:ℝ) : Matrix.toEuclideanLin (complexDiagonalExp d t) vc=complexOfRealVec (b.repr (P t ξ)) := by
    have hm : (realMatrix b (P t)).map Complex.ofReal=complexDiagonalExp d t := by
      rw [realMatrix_diagonal b (P t) _ (hP t)]
      ext i j
      by_cases hij:i=j
      · subst j; simp [complexDiagonalExp,← Complex.ofReal_mul,← Complex.ofReal_exp]
      · simp [complexDiagonalExp,Matrix.diagonal_apply_ne _ hij]
    rw [← hm]
    ext i
    simp only [vc,v,complexOfRealVec,Matrix.toLpLin_apply,Matrix.mulVec,dotProduct,Matrix.map_apply,
      WithLp.ofLp_toLp,← Complex.ofReal_mul,← Complex.ofReal_sum]
    apply congrArg Complex.ofReal
    have h := congrArg (fun w:EuclideanSpace ℝ ι => w i) (realMatrix_apply b (P t) (b.repr ξ))
    simpa only [Matrix.toLpLin_apply,WithLp.ofLp_toLp,Matrix.mulVec,dotProduct,LinearIsometryEquiv.symm_apply_apply] using h
  rw [← Complex.ofReal_neg,he,he,complexOfRealVec_norm,complexOfRealVec_norm,b.repr.norm_map,b.repr.norm_map] at hh
  exact hh

end
end YangEvenCuts
