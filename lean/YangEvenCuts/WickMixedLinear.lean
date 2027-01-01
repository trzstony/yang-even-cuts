import YangEvenCuts.WickQuadraticBlocks
import YangEvenCuts.FrameOneBodyTrace

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

noncomputable def centeredPhysicalOneBody (b:ℝ) : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] WickOp d where
  toFun H:=physicalOneBody H-((b:ℂ)*Matrix.trace H) • 1
  map_add' H G:=by
    unfold physicalOneBody
    simp only [Matrix.add_apply,add_smul,Finset.sum_add_distrib,Matrix.trace_add,mul_add]
    abel
  map_smul' a H:=by
    unfold physicalOneBody
    simp only [Matrix.smul_apply,smul_eq_mul,mul_smul,←Finset.smul_sum,Matrix.trace_smul,RingHom.id_apply,smul_sub]
    congr 1
    simp only [smul_eq_mul,smul_smul]
    ring

theorem centeredPhysicalOneBody_apply (b:ℝ) (H:Matrix (Fin d) (Fin d) ℂ) :
    centeredPhysicalOneBody b H=physicalOneBody H-((b:ℂ)*Matrix.trace H) • 1 := rfl

theorem hermitian_trace_real_cast (H:Matrix (Fin d) (Fin d) ℂ) (h:H.IsHermitian) :
    ((Matrix.trace H).re:ℂ)=Matrix.trace H := by
  rw [h.trace_eq_sum_eigenvalues,Complex.re_sum,Complex.ofReal_sum]
  simp

theorem wickHSsq_nonneg (H:Matrix (Fin d) (Fin d) ℂ) : 0≤wickHSsq H:=by unfold wickHSsq; positivity

theorem wickHSsq_zero_iff (H:Matrix (Fin d) (Fin d) ℂ) : wickHSsq H=0↔H=0 := by
  constructor
  · intro h
    unfold wickHSsq at h
    ext i j
    have hi:=Finset.sum_eq_zero_iff_of_nonneg (fun k _=>by positivity : ∀ k∈Finset.univ,0≤∑ l,‖H k l‖^2) |>.mp h i (Finset.mem_univ _)
    have hj:=Finset.sum_eq_zero_iff_of_nonneg (fun k _=>sq_nonneg ‖H i k‖) |>.mp hi j (Finset.mem_univ _)
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (H i j)])
  · rintro rfl
    simp [wickHSsq]

theorem wickHSsq_smul (a:ℂ) (H:Matrix (Fin d) (Fin d) ℂ) :
    wickHSsq (a • H)=‖a‖^2*wickHSsq H := by
  unfold wickHSsq
  simp only [Matrix.smul_apply,smul_eq_mul,norm_mul,mul_pow,←Finset.mul_sum]

theorem wickHSsq_star (H:Matrix (Fin d) (Fin d) ℂ) : wickHSsq (star H)=wickHSsq H := by
  unfold wickHSsq
  simp only [Matrix.star_apply,norm_star]
  rw [Finset.sum_comm]

noncomputable def wickHermPart (H:Matrix (Fin d) (Fin d) ℂ) := (1/2:ℂ) • (H+star H)
noncomputable def wickSkewPart (H:Matrix (Fin d) (Fin d) ℂ) := (-Complex.I/2:ℂ) • (H-star H)

theorem wickHermPart_hermitian (H:Matrix (Fin d) (Fin d) ℂ) : (wickHermPart H).IsHermitian := by
  change star (wickHermPart H)=wickHermPart H
  unfold wickHermPart
  simp [star_smul,star_add,add_comm]
theorem wickSkewPart_hermitian (H:Matrix (Fin d) (Fin d) ℂ) : (wickSkewPart H).IsHermitian := by
  change star (wickSkewPart H)=wickSkewPart H
  unfold wickSkewPart
  rw [star_smul,star_sub,star_star]
  have h:star (-Complex.I/2:ℂ)=Complex.I/2:=by simp [star_div,Complex.star_def]
  rw [h,show star H-H= -(H-star H) by abel,smul_neg,←neg_smul]
  congr 1
  ring

theorem wickHermSkew_decomp (H:Matrix (Fin d) (Fin d) ℂ) :
    H=wickHermPart H+Complex.I • wickSkewPart H := by
  unfold wickHermPart wickSkewPart
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  linear_combination (1/2:ℂ)*(H i j-star H i j)*Complex.I_mul_I

private theorem half_norm_sq_bound (a b:ℂ) (c:ℂ) (hc:‖c‖=1/2) :
    ‖c*(a+b)‖^2≤(‖a‖^2+‖b‖^2)/2 := by
  rw [norm_mul,hc,mul_pow]
  have h:=pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

theorem wickHermPart_HS_bound (H:Matrix (Fin d) (Fin d) ℂ) :
    wickHSsq (wickHermPart H)≤wickHSsq H := by
  have hstar:=wickHSsq_star H
  calc
    _ ≤ ∑ i:Fin d,∑ j:Fin d,(‖H i j‖^2+‖(star H) i j‖^2)/2:=by
      unfold wickHSsq wickHermPart
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact half_norm_sq_bound _ _ _ (by norm_num)
    _ = _ := by
      simp_rw [add_div,Finset.sum_add_distrib,←Finset.sum_div]
      change wickHSsq H/2+wickHSsq (star H)/2=_
      rw [hstar]
      ring

theorem wickSkewPart_HS_bound (H:Matrix (Fin d) (Fin d) ℂ) :
    wickHSsq (wickSkewPart H)≤wickHSsq H := by
  have hstar:=wickHSsq_star H
  calc
    _ ≤ ∑ i:Fin d,∑ j:Fin d,(‖H i j‖^2+‖(star H) i j‖^2)/2:=by
      unfold wickHSsq wickSkewPart
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      change ‖(-Complex.I/2)*(H i j - star H i j)‖^2≤_
      have hh:=half_norm_sq_bound (H i j) (-(star H i j)) (-Complex.I/2) (by simp [norm_div])
      simpa only [norm_neg,sub_eq_add_neg] using hh
    _ = _ := by
      simp_rw [add_div,Finset.sum_add_distrib,←Finset.sum_div]
      change wickHSsq H/2+wickHSsq (star H)/2=_
      rw [hstar]
      ring

end
end YangEvenCuts
