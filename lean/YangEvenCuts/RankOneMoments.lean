import YangEvenCuts.CoshResidualAssembly
import YangEvenCuts.ConcentrationMoments

/-! Exact finite spectral moment consequence of the rank-one
projection's exponentially conjugated norm estimate. -/
namespace YangEvenCuts
open scoped InnerProductSpace BigOperators
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem expGram_norm_sq (A:EndOp E) (x:E) (u:ℝ) :
    ‖expGram A u x‖^2=expGramQuad A x (2*u) := by
  unfold expGram
  rw [spectralDiag_norm_sq,expGramQuad_inner]
  unfold expGram
  congr 2
  apply congrArg (fun M:EndOp E => M x)
  apply spectralDiag_congr
  intro i
  rw [← Real.exp_add]
  congr 1
  ring

set_option maxHeartbeats 500000 in
set_option maxRecDepth 2048 in
theorem rank_one_product_bound (a b:E) (C:ℝ) (hC:0≤C)
    (h:∀ x:E, ‖(Inner.inner ℂ b x) • a‖≤C*‖x‖) :
    ‖a‖*‖b‖≤C := by
  by_cases hb:b=0
  · simp [hb,hC]
  have hb0 := norm_pos_iff.mpr hb
  have hh := h b
  have he : ‖Inner.inner ℂ b b‖=‖b‖^2 := by
    have he' : Inner.inner ℂ b b=((‖b‖^2:ℝ):ℂ) := by rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K _
    rw [he',Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  rw [norm_smul,he] at hh
  apply le_of_mul_le_mul_right _ hb0
  calc
    _ = ‖b‖^2*‖a‖ := by ring
    _ ≤ _ := hh

noncomputable def spectralWeights (A:EndOp E) (x:E) (i:Fin (Module.finrank ℂ E)) :=
    ‖(gramBasis A).repr x i‖^2

theorem spectralWeights_sum (A:EndOp E) (x:E) (hx:‖x‖=1) : ∑ i,spectralWeights A x i=1 := by
  unfold spectralWeights
  rw [← EuclideanSpace.norm_sq_eq,(gramBasis A).repr.norm_map,hx,one_pow]

theorem expGram_centered_moment (A:EndOp E) (x:E) (m u:ℝ) :
    expMoment (spectralWeights A x) (fun i => spectralRate A i-m) u=
      Real.exp (-u*m)*expGramQuad A x u := by
  unfold expMoment spectralWeights expGramQuad
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_sub,sub_eq_add_neg,Real.exp_add,neg_mul]
  ring

theorem rank_one_centered_exp_bound (A:EndOp E) (x:E) (m u:ℝ) (hu:0<u) (hx:‖x‖=1)
    (hm:∑ i,spectralWeights A x i*(spectralRate A i-m)=0)
    (h:∀ y:E, ‖(Inner.inner ℂ (expGram A (-u) x) y) • expGram A u x‖≤2*‖y‖) :
    ∑ i,spectralWeights A x i*Real.exp ((2*u)*|spectralRate A i-m|)≤8 := by
  have hb := rank_one_product_bound (expGram A u x) (expGram A (-u) x) 2 (by norm_num) h
  have hs := pow_le_pow_left₀ (by positivity : 0≤‖expGram A u x‖*‖expGram A (-u) x‖) hb 2
  rw [mul_pow,expGram_norm_sq,expGram_norm_sq,show 2*(-u)= -(2*u) by ring] at hs
  have hp : expMoment (spectralWeights A x) (fun i => spectralRate A i-m) (2*u)*
      expMoment (spectralWeights A x) (fun i => spectralRate A i-m) (-(2*u))≤4 := by
    rw [expGram_centered_moment,expGram_centered_moment]
    have he : Real.exp (-(2*u)*m)*Real.exp (-(-(2*u))*m)=1 := by
      rw [← Real.exp_add,show -(2*u)*m+ -(-(2*u))*m=0 by ring,Real.exp_zero]
    calc
      _ = (Real.exp (-(2*u)*m)*Real.exp (-(-(2*u))*m))*
        (expGramQuad A x (2*u)*expGramQuad A x (-(2*u))) := by ring
      _ ≤ _ := by rw [he,one_mul]; norm_num at hs ⊢; exact hs
  exact absolute_exp_of_product _ _ (fun i => sq_nonneg _) (spectralWeights_sum A x hx) hm _ (by positivity) hp

end
end YangEvenCuts
