import YangEvenCuts.NormalizedContraction
import YangEvenCuts.VolumeHessian

namespace YangEvenCuts
open scoped InnerProductSpace
noncomputable def pairNorm {d:ℕ} (w:Form d 2) : ℝ := Real.sqrt (normSq w)

theorem pairNorm_eq {d:ℕ} (w:Form d 2) :
    pairNorm w=‖(WithLp.toLp 2 w:HilbertForm d 2)‖ := by
  unfold pairNorm
  rw [← hilbertForm_normSq (WithLp.toLp 2 w),Real.sqrt_sq (norm_nonneg _)]

theorem pairNorm_nonneg {d:ℕ} (w:Form d 2) : 0≤pairNorm w := Real.sqrt_nonneg _

theorem pairNorm_add_le {d:ℕ} (v w:Form d 2) : pairNorm (v+w)≤pairNorm v+pairNorm w := by
  rw [pairNorm_eq,pairNorm_eq,pairNorm_eq]
  exact norm_add_le _ _

theorem pairNorm_sub_le {d:ℕ} (v w:Form d 2) : pairNorm (v-w)≤pairNorm v+pairNorm w := by
  rw [pairNorm_eq,pairNorm_eq,pairNorm_eq]
  exact norm_sub_le _ _

theorem pairNorm_smul {d:ℕ} (a:ℂ) (v:Form d 2) : pairNorm (a • v)=‖a‖*pairNorm v := by
  rw [pairNorm_eq,pairNorm_eq]
  change ‖a • (WithLp.toLp 2 v:HilbertForm d 2)‖= _
  exact norm_smul _ _

theorem pairNorm_unit {d:ℕ} (w:Form d 2) (hw:IsUnit w) : pairNorm w=1 := by
  unfold pairNorm
  rw [show normSq w=1 from hw,Real.sqrt_one]

theorem pairNorm_normalization {d:ℕ} (w:Form d 2) (hw:0<normSq w) :
    ((pairNorm w:ℝ):ℂ) • normForm w=w := by
  have ha : 0<pairNorm w := Real.sqrt_pos.mpr hw
  funext I
  change (pairNorm w:ℂ)*((((pairNorm w)⁻¹:ℝ):ℂ)*w I)=w I
  rw [← mul_assoc]
  rw [← Complex.ofReal_mul,mul_inv_cancel₀ ha.ne',Complex.ofReal_one,one_mul]

/-- Extension of the unit two-form concentration residual to every two-form.
The factor in front of the linear occupation error is the norm of the form. -/
theorem contraction_error_all {n:ℕ} (R a b:ℝ) (ha:0≤a) (hb:0≤b) (x:PlaneFock n)
    (hunit:∀ w:Form (2*n) 2,IsUnit w→
      ‖centeredQuad (normalizedLower R w) x‖≤a*‖normalizedLower R w x‖+b)
    (w:Form (2*n) 2) :
    ‖centeredQuad (normalizedLower R w) x‖≤
      a*pairNorm w*‖normalizedLower R w x‖+b*(pairNorm w)^2 := by
  by_cases hw:normSq w=0
  · have he : w=0 := funext ((normSq_eq_zero_iff w).mp hw)
    subst w
    simp [normalizedLower_zero,centeredQuad,centeredCross,pairNorm,normSq]
  · have hp : 0<normSq w := lt_of_le_of_ne (normSq_nonneg _) (Ne.symm hw)
    let c := pairNorm w
    have hc : 0<c := Real.sqrt_pos.mpr hp
    have he : (c:ℂ) • normForm w=w := pairNorm_normalization w hp
    have hA : normalizedLower R w=(c:ℂ) • normalizedLower R (normForm w) := by
      calc
        _ = normalizedLower R ((c:ℂ) • normForm w) := congrArg (normalizedLower R) he.symm
        _ = _ := by rw [normalizedLower_smul,Complex.star_def,Complex.conj_ofReal]
    have hQ : centeredQuad (normalizedLower R w) x=((c^2:ℝ):ℂ) • centeredQuad (normalizedLower R (normForm w)) x := by
      rw [hA,centeredQuad_scale,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.le]
    have hn : ‖normalizedLower R w x‖=c*‖normalizedLower R (normForm w) x‖ := by
      rw [hA,LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.le]
    have h := hunit (normForm w) (normForm_unit w hp)
    rw [hQ,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg c),hn]
    change c^2*‖centeredQuad (normalizedLower R (normForm w)) x‖ ≤
      a*c*(c*‖normalizedLower R (normForm w) x‖)+b*c^2
    calc
      _ ≤ c^2*(a*‖normalizedLower R (normForm w) x‖+b) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg c)
      _ = _ := by ring

end YangEvenCuts
