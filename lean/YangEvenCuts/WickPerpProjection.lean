import YangEvenCuts.WickSpectralFamily

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

noncomputable def wickPerpProj (z₁ z₂:E) : E→ₗ[ℂ] E where
  toFun x:=x-(Inner.inner ℂ z₁ x) • z₁-(Inner.inner ℂ z₂ x) • z₂
  map_add' x y:=by simp only [inner_add_right,add_smul]; abel
  map_smul' c x:=by simp only [inner_smul_right,smul_sub,smul_smul]; rfl

theorem wickPerpProj_apply (z₁ z₂ x:E) :
    wickPerpProj z₁ z₂ x=x-(Inner.inner ℂ z₁ x) • z₁-(Inner.inner ℂ z₂ x) • z₂:=rfl

theorem wickPerpProj_orth (z₁ z₂ x:E) (h1:‖z₁‖=1) (h2:‖z₂‖=1)
    (h12:Inner.inner ℂ z₁ z₂=0) :
    Inner.inner ℂ z₁ (wickPerpProj z₁ z₂ x)=0 ∧ Inner.inner ℂ z₂ (wickPerpProj z₁ z₂ x)=0 := by
  have h21:Inner.inner ℂ z₂ z₁=0:=inner_eq_zero_symm.mpr h12
  have hh1:Inner.inner ℂ z₁ z₁=1:=by rw [inner_self_eq_norm_sq_to_K,h1]; norm_num
  have hh2:Inner.inner ℂ z₂ z₂=1:=by rw [inner_self_eq_norm_sq_to_K,h2]; norm_num
  rw [wickPerpProj_apply]
  constructor
  · simp [inner_sub_right,inner_smul_right,h1,h12]
  · simp [inner_sub_right,inner_smul_right,h21,h2]

theorem wickPerpProj_normSq (z₁ z₂ x:E) (h1:‖z₁‖=1) (h2:‖z₂‖=1)
    (h12:Inner.inner ℂ z₁ z₂=0) :
    ‖x‖^2=‖Inner.inner ℂ z₁ x‖^2+‖Inner.inner ℂ z₂ x‖^2+‖wickPerpProj z₁ z₂ x‖^2:=by
  let a:=Inner.inner ℂ z₁ x
  let b:=Inner.inner ℂ z₂ x
  let y:=wickPerpProj z₁ z₂ x
  obtain ⟨hy1,hy2⟩:=wickPerpProj_orth z₁ z₂ x h1 h2 h12
  have he:x=a • z₁+b • z₂+y:=by unfold a b y; rw [wickPerpProj_apply]; abel
  have hxy:Inner.inner ℂ (a • z₁+b • z₂) y=0:=by
    rw [inner_add_left,inner_smul_left,inner_smul_left,show Inner.inner ℂ z₁ y=0 from hy1,show Inner.inner ℂ z₂ y=0 from hy2]
    simp
  have hab:Inner.inner ℂ (a • z₁) (b • z₂)=0:=by rw [inner_smul_left,inner_smul_right,h12]; simp
  conv_lhs=>rw [he]
  rw [norm_add_sq (𝕜:=ℂ),hxy,RCLike.zero_re,mul_zero,add_zero,norm_add_sq (𝕜:=ℂ),hab,RCLike.zero_re,mul_zero,add_zero,norm_smul,norm_smul,h1,h2,mul_one,mul_one]

theorem wickPerpProj_contract (z₁ z₂ x:E) (h1:‖z₁‖=1) (h2:‖z₂‖=1)
    (h12:Inner.inner ℂ z₁ z₂=0) : ‖wickPerpProj z₁ z₂ x‖≤‖x‖:=by
  have hh:=wickPerpProj_normSq z₁ z₂ x h1 h2 h12
  nlinarith [norm_nonneg x,norm_nonneg (wickPerpProj z₁ z₂ x),sq_nonneg ‖Inner.inner ℂ z₁ x‖,sq_nonneg ‖Inner.inner ℂ z₂ x‖]

theorem wickPerpProj_symmetric (z₁ z₂:E) : (wickPerpProj z₁ z₂).IsSymmetric:=by
  intro x y
  simp only [wickPerpProj_apply,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right]
  rw [inner_conj_symm (𝕜:=ℂ) x z₁,inner_conj_symm (𝕜:=ℂ) x z₂]
  ring

theorem wickPerpProj_adjoint (z₁ z₂:E) : (wickPerpProj z₁ z₂).adjoint=wickPerpProj z₁ z₂:=by
  exact (wickPerpProj_symmetric z₁ z₂).adjoint_eq

theorem wickHS_perp_split {ι:Type*} [Fintype ι] (e:OrthonormalBasis ι ℂ E)
    (A:E→ₗ[ℂ] F) (z₁ z₂:E) (h1:‖z₁‖=1) (h2:‖z₂‖=1) (h12:Inner.inner ℂ z₁ z₂=0) :
    (∑ i,‖A (e i)‖^2)=‖A z₁‖^2+‖A z₂‖^2+∑ i,‖A (wickPerpProj z₁ z₂ (e i))‖^2 := by
  let f:=stdOrthonormalBasis ℂ F
  have ha:=wickHS_basis_invariant A e f
  have hb:=wickHS_basis_invariant (A.comp (wickPerpProj z₁ z₂)) e f
  rw [LinearMap.adjoint_comp,wickPerpProj_adjoint] at hb
  simp only [LinearMap.comp_apply] at hb
  rw [ha,hb,←f.sum_sq_norm_inner_left (A z₁),←f.sum_sq_norm_inner_left (A z₂),←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hh:=wickPerpProj_normSq z₁ z₂ (A.adjoint (f i)) h1 h2 h12
  rw [LinearMap.adjoint_inner_right,LinearMap.adjoint_inner_right] at hh
  exact hh

end
end YangEvenCuts
