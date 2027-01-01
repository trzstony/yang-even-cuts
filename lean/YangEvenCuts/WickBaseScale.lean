import YangEvenCuts.WickBaseEndpoint

namespace YangEvenCuts

noncomputable def wickTau (q μ:ℝ) : ℝ := max (1/2) (max (Real.sqrt μ) μ)+q^(-(1/100:ℝ))

theorem wickBase_slack (q S μ:ℝ) (hq:(2:ℝ)^100≤q) (hS:q/4≤S) :
    2*S*(μ+q^(-(1/6:ℝ)))+(q^(1/3:ℝ))^2≤2*S*wickTau q μ := by
  have hq1:1≤q:=(by norm_num : (1:ℝ)≤2^100).trans hq
  have hq0:0<q:=by linarith
  have hS0:0≤S:=by linarith
  have hx:(2:ℝ)≤q^(1/100:ℝ):=by
    have hh:=Real.rpow_le_rpow (by positivity : 0≤(2:ℝ)^100) hq (by norm_num : 0≤(1/100:ℝ))
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : 0≤(2:ℝ))] at hh
    norm_num at hh
    exact hh
  have ha:2≤q^(1/6-1/100:ℝ):=hx.trans (Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num))
  have h4:(4:ℝ)≤q^(2/100:ℝ):=by
    have he:(q^(1/100:ℝ))^2=q^(2/100:ℝ):=by rw [←Real.rpow_natCast,←Real.rpow_mul hq0.le]; norm_num
    rw [←he]
    nlinarith [sq_nonneg (q^(1/100:ℝ)-2)]
  have hb:4≤q^(1/3-1/100:ℝ):=h4.trans (Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num))
  have ha' : 2*q^(-(1/6:ℝ))≤q^(-(1/100:ℝ)):=by
    have hh:=mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hq0.le (-(1/6:ℝ)))
    rw [←Real.rpow_add hq0] at hh
    convert hh using 2 <;> ring
  have hb' : 4*(q^(1/3:ℝ))^2≤q*q^(-(1/100:ℝ)):=by
    have hh:=mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hq0.le (2/3:ℝ))
    rw [←Real.rpow_add hq0] at hh
    have he:(q^(1/3:ℝ))^2=q^(2/3:ℝ):=by rw [←Real.rpow_natCast,←Real.rpow_mul hq0.le]; norm_num
    have hprod:q*q^(-(1/100:ℝ))=q^(1-1/100:ℝ):=by
      rw [show (1-1/100:ℝ)=1+(-(1/100:ℝ)) by ring,Real.rpow_add hq0,Real.rpow_one]
    rw [he,hprod]
    convert hh using 2 <;> ring
  have hs:=mul_le_mul_of_nonneg_left ha' hS0
  have hs':q*q^(-(1/100:ℝ))≤4*S*q^(-(1/100:ℝ)):=by gcongr; linarith
  have hμ:μ≤max (1/2) (max (Real.sqrt μ) μ):=(le_max_right _ _).trans (le_max_right _ _)
  have hμ':2*S*μ≤2*S*(max (1/2) (max (Real.sqrt μ) μ)):=by gcongr
  unfold wickTau
  nlinarith

theorem wickBase_degree_two_tau {n:ℕ} (q J m j:ℕ) (hq:(2:ℝ)^100≤q)
    (b α S μ:ℝ) (hα:0<α) (hS₁:(q:ℝ)/4≤S) (hS₂:S≤q/2)
    (hμ:0≤μ) (hμ₂:μ≤2)
    (hD:4*(q:ℝ)^(1/14:ℝ)/α≤(q:ℝ)^(1/3:ℝ)/100)
    (w₀:Form (2*n) 2) (hw:IsUnit w₀)
    (ξ:PlaneFock n) (hξ:WickTestClass q J m j (wickPhysicalTests b α S μ w₀) ξ)
    (v:Form (2*n+2*n) 2) :
    ‖wickFock b (gradeEmbed v) ξ‖≤Real.sqrt (2*S*wickTau q μ)*‖gradeEmbed v‖ := by
  have hq1:1≤q:=by exact_mod_cast ((by norm_num : (1:ℝ)≤2^100).trans hq)
  have h:=wickBase_degree_two q J m j hq1 b α S μ hα hS₁ hS₂ hμ hμ₂ hD w₀ hw ξ hξ v
  have hS:0≤S:=by linarith [show 0≤(q:ℝ) by positivity]
  have ht:0≤wickTau q μ:=by unfold wickTau; exact add_nonneg ((by norm_num : (0:ℝ)≤1/2).trans (le_max_left _ _)) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact h.trans (mul_le_mul_of_nonneg_right (wickBase_slack q S μ hq hS₁) (by positivity))

end YangEvenCuts
