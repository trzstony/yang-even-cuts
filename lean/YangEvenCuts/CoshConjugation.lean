import YangEvenCuts.ExpBandCommutator
import YangEvenCuts.CoshQuadratic
import YangEvenCuts.CoshScalarBounds
import YangEvenCuts.SpectralDiagAlgebra

/-! Quantitative conjugation by the positive square root of cosh(uD). -/
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def coshHalfFun (u z:ℝ) : ℝ := Real.sqrt (Real.cosh (u*Real.sqrt z))
noncomputable def coshHalf (A:EndOp E) (u:ℝ) := spectralDiag A (coshHalfFun u)
noncomputable def coshHalfInv (A:EndOp E) (u:ℝ) := spectralDiag A (fun z => (coshHalfFun u z)⁻¹)
noncomputable def conjugationError (A T:EndOp E) (u:ℝ) :=
  opComm (coshHalf A u) T * coshHalfInv A u

theorem coshHalfFun_pos (u z:ℝ) : 0<coshHalfFun u z :=
  Real.sqrt_pos_of_pos (Real.cosh_pos _)

theorem coshHalf_sq (A:EndOp E) (u:ℝ) : coshHalf A u*coshHalf A u=coshGram A u := by
  unfold coshHalf coshGram
  rw [spectralDiag_mul]
  apply spectralDiag_congr
  intro i
  exact Real.mul_self_sqrt (Real.cosh_pos _).le

theorem coshHalf_inverse (A:EndOp E) (u:ℝ) : coshHalf A u*coshHalfInv A u=1 := by
  unfold coshHalf coshHalfInv
  rw [spectralDiag_mul,← spectralDiag_one A]
  apply spectralDiag_congr
  intro i
  exact mul_inv_cancel₀ (coshHalfFun_pos _ _).ne'

theorem coshHalfInv_inverse (A:EndOp E) (u:ℝ) : coshHalfInv A u*coshHalf A u=1 := by
  unfold coshHalfInv coshHalf
  rw [spectralDiag_mul,← spectralDiag_one A]
  apply spectralDiag_congr
  intro i
  exact inv_mul_cancel₀ (coshHalfFun_pos _ _).ne'

theorem conjugationError_eq (A T:EndOp E) (u:ℝ) :
    T+conjugationError A T u=coshHalf A u*T*coshHalfInv A u := by
  unfold conjugationError opComm
  rw [sub_mul,mul_assoc T,coshHalf_inverse,mul_one]
  abel

theorem coshHalfFun_lower (u j z:ℝ) (hu:0≤u) (hj:1≤j) (hz:j^2≤z) :
    Real.exp (u*j/2)/2≤coshHalfFun u z := by
  have hjz := Real.sqrt_le_sqrt hz
  rw [Real.sqrt_sq (by linarith : 0≤j)] at hjz
  have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hjz hu)
  have hc := (cosh_exp_sandwich (u*Real.sqrt z) (by positivity)).1
  have he : (Real.exp (u*j/2)/2)^2=Real.exp (u*j)/4 := by
    rw [div_pow,pow_two,← Real.exp_add,show u*j/2+u*j/2=u*j by ring]
    norm_num
  have hh : (Real.exp (u*j/2)/2)^2≤(coshHalfFun u z)^2 := by
    rw [he,coshHalfFun,Real.sq_sqrt (Real.cosh_pos _).le]
    linarith [Real.exp_nonneg (u*j)]
  exact le_of_sq_le_sq hh (coshHalfFun_pos _ _).le

theorem coshHalfInv_band_norm (A:EndOp E) (u j:ℝ) (hu:0≤u) (hj:1≤j) (x:E) (hx:x∈gramBand A j) :
    ‖coshHalfInv A u x‖≤(2*Real.exp (-u*j/2))*‖x‖ := by
  unfold coshHalfInv
  apply spectralDiag_band_norm A _ j _ (by positivity) _ x hx
  intro z hz _
  have hh := coshHalfFun_lower u j z hu hj hz
  rw [abs_of_nonneg (inv_nonneg.mpr (coshHalfFun_pos _ _).le)]
  calc
    _ ≤ (Real.exp (u*j/2)/2)⁻¹ := (inv_le_inv₀ (coshHalfFun_pos _ _) (by positivity)).mpr hh
    _ = _ := by rw [show -u*j/2= -(u*j/2) by ring,Real.exp_neg]; ring

theorem coshGram_exp (A:EndOp E) (u:ℝ) :
    coshGram A u=(1/2:ℂ) • (expGram A u+expGram A (-u)) := by
  unfold coshGram expGram
  rw [spectralDiag_add,show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,spectralDiag_real_smul]
  apply spectralDiag_congr
  intro i
  rw [Real.cosh_eq,neg_mul]
  ring

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
theorem coshGram_block_comm_bound (A T:EndOp E) (k j:ℝ) (hk:1≤k) (hj:1≤j)
    (C:ℝ) (hC:0≤C)
    (hT:∀ y:gramBand A j, ‖bandBlock A k j (opComm (gramD A) T) y‖≤C*‖y‖)
    (u:ℝ) (hu:0≤u) (x:gramBand A j) :
    ‖bandBlock A k j (opComm (coshGram A u) T) x‖≤u*Real.exp (u*(1+max k j))*C*‖x‖ := by
  have h1 := expGram_block_comm_bound A T k j hk hj C hC hT u x
  have h2 := expGram_block_comm_bound A T k j hk hj C hC hT (-u) x
  rw [abs_of_nonneg hu] at h1
  rw [abs_neg,abs_of_nonneg hu] at h2
  have he : bandBlock A k j (opComm (coshGram A u) T) x=
      (1/2:ℂ) • (bandBlock A k j (opComm (expGram A u) T) x+
      bandBlock A k j (opComm (expGram A (-u)) T) x) := by
    apply Subtype.ext
    simp only [Submodule.coe_smul,Submodule.coe_add,bandBlock_apply,opComm,
      LinearMap.sub_apply,mul_apply_eq_comp,coshGram_exp,LinearMap.smul_apply,
      LinearMap.add_apply,map_smul,map_add,map_sub]
    module
  rw [he,norm_smul,show ‖(1/2:ℂ)‖=1/2 by norm_num]
  have hh := norm_add_le (bandBlock A k j (opComm (expGram A u) T) x)
    (bandBlock A k j (opComm (expGram A (-u)) T) x)
  linarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
theorem conjugationError_block_bound (A T:EndOp E) (k j:ℝ) (hk:1≤k) (hj:1≤j)
    (C:ℝ) (hC:0≤C)
    (hT:∀ y:gramBand A j, ‖bandBlock A k j (opComm (gramD A) T) y‖≤C*‖y‖)
    (u:ℝ) (hu:0≤u) (x:gramBand A j) :
    ‖bandBlock A k j (conjugationError A T u) x‖≤
      4*u*Real.exp (u*(1+|k-j|/2))*C*‖x‖ := by
  let p := Real.exp (u*k/2)/2
  let q := Real.exp (u*j/2)/2
  let M := u*Real.exp (u*(1+max k j))*C
  have hp : 0<p := by dsimp [p]; positivity
  have hq : 0<q := by dsimp [q]; positivity
  have hM : 0≤M := by dsimp [M]; positivity
  have hres (y:gramBand A j) :
      ‖bandBlock A k j (opComm (spectralDiag A (fun z => coshHalfFun u z*coshHalfFun u z)) T) y‖≤M*‖y‖ := by
    rw [← spectralDiag_mul,← coshHalf,coshHalf_sq]
    exact coshGram_block_comm_bound A T k j hk hj C hC hT u hu y
  let y : gramBand A j := ⟨coshHalfInv A u x,spectralDiag_band_mem A _ j x x.property⟩
  have hy : ‖y‖≤(2*Real.exp (-u*j/2))*‖x‖ := coshHalfInv_band_norm A u j hu hj x x.property
  have hh := bandDiag_comm_bound_of_residual A T (coshHalfFun u) k j p q M (by positivity) hM
    (fun z hz _ => coshHalfFun_lower u k z hu hk hz)
    (fun z hz _ => coshHalfFun_lower u j z hu hj hz) hres y
  have he : bandBlock A k j (conjugationError A T u) x =
      bandBlock A k j (opComm (coshHalf A u) T) y := by
    apply Subtype.ext
    rfl
  rw [he]
  have hden : Real.exp (u*max k j/2)/2≤p+q := by
    rcases le_total k j with h|h
    · rw [max_eq_right h]; dsimp [q] at *; linarith
    · rw [max_eq_left h]; dsimp [p] at *; linarith
  have hd : 0<Real.exp (u*max k j/2)/2 := by positivity
  have hratio : M/(p+q) ≤ M/(Real.exp (u*max k j/2)/2) :=
    div_le_div_of_nonneg_left hM hd hden
  have hcoef : M/(Real.exp (u*max k j/2)/2)*(2*Real.exp (-u*j/2))≤
      4*u*Real.exp (u*(1+|k-j|/2))*C := by
    have hmax : max k j-j≤|k-j| := by
      rcases le_total k j with h|h
      · rw [max_eq_right h]; simpa using abs_nonneg (k-j)
      · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    have hExp : Real.exp (u*(1+max k j/2-j/2))≤Real.exp (u*(1+|k-j|/2)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hu)
    dsimp [M]
    rw [div_div_eq_mul_div,div_eq_mul_inv,← Real.exp_neg]
    calc
      _ = 4*u*Real.exp (u*(1+max k j/2-j/2))*C := by
        rw [show u*max k j/2= u*max k j/2 by rfl]
        have he' : Real.exp (u*(1+max k j))*Real.exp (-(u*max k j/2))*Real.exp (-u*j/2)=
            Real.exp (u*(1+max k j/2-j/2)) := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
        rw [← he']; ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ M/(p+q)*‖y‖ := hh
    _ ≤ M/(Real.exp (u*max k j/2)/2)*((2*Real.exp (-u*j/2))*‖x‖) :=
      mul_le_mul hratio hy (norm_nonneg _) (by positivity)
    _ = (M/(Real.exp (u*max k j/2)/2)*(2*Real.exp (-u*j/2)))*‖x‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)

end
end YangEvenCuts
