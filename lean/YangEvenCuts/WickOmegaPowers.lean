import YangEvenCuts.WickOmegaGrade
import YangEvenCuts.WickNormalSupport

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

noncomputable def wickOmegaScaled (b:ℝ) (d:ℕ) : AuxOp d := (-(b:ℂ)) • wickOmega d

theorem wickOmegaScaled_grade (b:ℝ) {a:ℕ} (v:Form (d+d) a) :
    ∃ w:Form (d+d) (a-2),wickOmegaScaled b d (gradeEmbed v)=gradeEmbed w := by
  by_cases ha:2≤a
  · let v':Form (d+d) (2+(a-2)):=regrade (by omega) v
    have hv:gradeEmbed v'=gradeEmbed v:=gradeEmbed_regrade _ _
    rw [←hv,wickOmegaScaled,LinearMap.smul_apply,wickOmega_grade,←gradeEmbed_smul]
    exact ⟨_,rfl⟩
  · refine ⟨0,?_⟩
    rw [wickOmegaScaled,LinearMap.smul_apply,wickOmega_grade_excess v (by omega),smul_zero,gradeEmbed_zero]

theorem wickOmegaScaled_powers_grade (b:ℝ) {a:ℕ} (v:Form (d+d) a) (j:ℕ) :
    ∃ w:Form (d+d) (a-2*j),((wickOmegaScaled b d)^j) (gradeEmbed v)=gradeEmbed w := by
  induction j with
  | zero => exact ⟨regrade (by omega) v,by rw [pow_zero,one_apply_eq_self,gradeEmbed_regrade]⟩
  | succ j ih =>
    obtain ⟨w,hw⟩:=ih
    rw [pow_succ',mul_apply_eq_comp,hw]
    obtain ⟨z,hz⟩:=wickOmegaScaled_grade b w
    exact ⟨regrade (by omega) z,by rw [gradeEmbed_regrade,hz]⟩

theorem wickOmegaScaled_powers_zero (b:ℝ) {a:ℕ} (v:Form (d+d) a) (j:ℕ) (h:a<2*j) :
    ((wickOmegaScaled b d)^j) (gradeEmbed v)=0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp]
    by_cases h':a<2*j
    · rw [ih h',map_zero]
    · obtain ⟨w,hw⟩:=wickOmegaScaled_powers_grade b v j
      rw [hw,wickOmegaScaled,LinearMap.smul_apply,wickOmega_grade_excess w (by omega),smul_zero]

theorem wickOmegaScaled_support (b:ℝ) (n:ℕ) (x:Reused.Fk (WickLabel d)) (hx:FockDegreeLE n x) :
    FockDegreeLE n (wickOmegaScaled b d x) := by
  rw [wickOmegaScaled,LinearMap.smul_apply,wickOmega,LinearMap.sum_apply]
  apply FockDegreeLE_smul
  apply FockDegreeLE_sum
  intro i _
  rw [omegaPair_eq_ann]
  exact physicalOrderedAnn_support _ n x hx

theorem wickOmegaScaled_support_pow (b:ℝ) (n j:ℕ) (x:Reused.Fk (WickLabel d)) (hx:FockDegreeLE n x) :
    FockDegreeLE n (((wickOmegaScaled b d)^j) x) := by
  induction j with
  | zero=>simpa using hx
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact wickOmegaScaled_support b n _ ih

theorem wickOmegaScaled_pow_bound (b q:ℝ) (n j:ℕ) (hb:0≤b) (hd:b^2*(d:ℝ)≤q)
    (x:Reused.Fk (WickLabel d)) (hx:FockDegreeLE n x) :
    ‖((wickOmegaScaled b d)^j) x‖≤(Real.sqrt (q*(n.choose 2:ℝ)))^j*‖x‖ := by
  induction j with
  | zero=>simp
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp,pow_succ']
    calc
      _ ≤ Real.sqrt (q*(n.choose 2:ℝ))*‖((wickOmegaScaled b d)^j) x‖ :=
        wickOmega_scaled_bound b q n _ (wickOmegaScaled_support_pow b n j x hx) hb hd
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _)

end
end YangEvenCuts
