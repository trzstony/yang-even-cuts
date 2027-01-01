import YangEvenCuts.WickOmegaMass

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wick_sqrt_sum_cap {ι:Type*} [Fintype ι] (f:ι→ℝ) (r:ℝ) (z:ℝ)
    (hr:0≤r) (hz:0≤z) (hf:(∑ i,f i^2)≤r*z^2) :
    (∑ i,f i)≤Real.sqrt ((Fintype.card ι:ℝ)*r)*z := by
  have hc:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _:ι=> (1:ℝ)) f
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hc
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (Fintype.card ι:ℝ)*(∑ i,f i^2) :=hc
    _ ≤ (Fintype.card ι:ℝ)*(r*z^2) :=mul_le_mul_of_nonneg_left hf (by positivity)
    _ = _ :=by ring

theorem wickOmega_band_bound (n:ℕ) (x:Reused.Fk (WickLabel d)) (hx:FockDegreeLE n x) :
    ‖wickOmega d x‖≤Real.sqrt ((d:ℝ)*(n.choose 2:ℝ))*‖x‖ := by
  have hsum:=wickOmegaPair_mass n x hx
  have hc:=wick_sqrt_sum_cap (fun i:Fin d=>‖wickOmegaPair i x‖) (n.choose 2:ℝ) ‖x‖
    (by positivity) (norm_nonneg _) hsum
  rw [Fintype.card_fin] at hc
  rw [wickOmega,LinearMap.sum_apply]
  exact (norm_sum_le _ _).trans hc

theorem wickOmega_scaled_bound (b:ℝ) (q:ℝ) (n:ℕ) (x:Reused.Fk (WickLabel d))
    (hx:FockDegreeLE n x) (hb:0≤b) (hd:b^2*(d:ℝ)≤q) :
    ‖((-(b:ℂ)) • wickOmega d) x‖≤Real.sqrt (q*(n.choose 2:ℝ))*‖x‖ := by
  rw [LinearMap.smul_apply,norm_smul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb]
  calc
    _ ≤ b*(Real.sqrt ((d:ℝ)*(n.choose 2:ℝ))*‖x‖) :=
      mul_le_mul_of_nonneg_left (wickOmega_band_bound n x hx) hb
    _ ≤ _ := by
      have he:b=Real.sqrt (b^2):=by rw [Real.sqrt_sq_eq_abs,abs_of_nonneg hb]
      rw [←mul_assoc,he,←Real.sqrt_mul (sq_nonneg b)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply Real.sqrt_le_sqrt
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right hd (by positivity)

end
end YangEvenCuts
