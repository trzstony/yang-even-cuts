import YangEvenCuts.WickInitialScaleConditions

namespace YangEvenCuts

private theorem gamma_test_bound (r q γ α c M:ℝ) (hr:0<r) (hq:0<q)
    (hγ:r/q≤γ^2) (hα:0≤α) (hc:0≤c) (hM:0≤M)
    (hroot:α*Real.sqrt q≤2*c*M*Real.sqrt r)
    (hcap:c≤1/(8*M)) (hMp:0<M) :
    16/γ^2*α^2≤1 := by
  have hg:0<γ^2:=(div_pos hr hq).trans_le hγ
  have hh := pow_le_pow_left₀ (show 0≤α*Real.sqrt q by positivity) hroot 2
  simp only [mul_pow,Real.sq_sqrt hq.le,Real.sq_sqrt hr.le] at hh
  norm_num at hh
  have hcap':8*c*M≤1:=by
    have he: c*(8*M)≤1:=(le_div_iff₀ (by positivity)).1 hcap
    linarith
  have hs := pow_le_pow_left₀ (show 0≤8*c*M by positivity) hcap' 2
  rw [mul_pow,mul_pow] at hs
  norm_num at hs
  calc
    _ ≤ 16/(r/q)*α^2:=mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (div_pos hr hq) hγ) (sq_nonneg _)
    _ = 16*(α^2*q)/r:=by field_simp [hr.ne',hq.ne']
    _ ≤ 16*(4*c^2*M^2*r)/r:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) hr.le
    _ = 64*c^2*M^2:=by field_simp [hr.ne']; ring
    _ ≤ _ := hs

theorem wickInitialAlpha_Hsmall {r s t:ℕ} (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (C₀:ℝ) (hC:0<C₀) (hs:(s:ℝ)≤C₀*(r:ℝ)^2) :
    16/(oneBodyGamma (slotFraction (r+s+t) r) (slotFraction (r+s+t) t))^2*
      (wickInitialAlpha (2*s) (wickInitialc₀ C₀))^2≤1 := by
  let q:ℕ:=2*s
  let M:=wickInitialC₀ C₀
  let c:=wickInitialc₀ C₀
  let α:=wickInitialAlpha q c
  have hq:2≤q:=by dsimp [q]; omega
  have hcp:0<c:=wickInitialc₀_pos C₀
  have hMp:0<M:=zero_lt_one.trans_le (wickInitialC₀_ge_one C₀)
  have hα:0≤α:=(wickInitialAlpha_pos hq hcp).le
  have hh:=wickInitialAlpha_sqrt hq hcp.le
  have hp:((q:ℝ))^(1/4:ℝ)≤M*Real.sqrt r:=
    (wickInitial_qfourth hr C₀ hC hs).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  have hroot:α*Real.sqrt q≤2*c*M*Real.sqrt r:=by
    exact hh.trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by ring))
  have hg:=wickInitial_gamma_lower hr hrs hst
  have hg':(r:ℝ)/(q:ℝ)≤(oneBodyGamma (slotFraction (r+s+t) r) (slotFraction (r+s+t) t))^2:=by
    dsimp [q]; push_cast; exact hg
  exact gamma_test_bound r q _ α c M (by exact_mod_cast hr) (by exact_mod_cast (show 0<q by omega))
    hg' hα hcp.le hMp.le hroot (wickInitialc₀_caps C₀).2.2.2 hMp

theorem wickInitialAlpha_parameters {r s t:ℕ} (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (C₀:ℝ) (hC:0<C₀) (hs:(s:ℝ)≤C₀*(r:ℝ)^2) :
    let R:=particleR (r+s+t) s
    let K:=transferConstant (2*(r+s+t)) (2*r) (2*s) (2*t)
      (particleR (r+s+t) r) R (particleR (r+s+t) t)
    let α:=wickInitialAlpha (2*s) (wickInitialc₀ C₀)
    0<α ∧ α≤1 ∧ 2*α≤orderedRadius ∧
    2*α*Real.sqrt R≤concentrationU r K ∧
    2*α*Real.sqrt R*(10016*concentrationConstant*concentrationSigma r K)≤1 ∧
    16/(oneBodyGamma (slotFraction (r+s+t) r) (slotFraction (r+s+t) t))^2*α^2≤1 := by
  dsimp only
  let R:=particleR (r+s+t) s
  let K:=transferConstant (2*(r+s+t)) (2*r) (2*s) (2*t)
      (particleR (r+s+t) r) R (particleR (r+s+t) t)
  let c:=wickInitialc₀ C₀
  let M:=wickInitialC₀ C₀
  let α:=wickInitialAlpha (2*s) c
  let σ:=concentrationSigma r K
  let u:=concentrationU r K
  have hq:2≤2*s:=by omega
  have hc:0<c:=wickInitialc₀_pos C₀
  have hα:0<α:=wickInitialAlpha_pos hq hc
  have hα2:α≤2*c:=wickInitialAlpha_le hq hc.le
  obtain ⟨hc1,hc2,hc3,hc4⟩:=wickInitialc₀_caps C₀
  have hM:0<M:=zero_lt_one.trans_le (wickInitialC₀_ge_one C₀)
  have hCpos:=concentrationConstant_pos
  have hp:0<44*10016*concentrationConstant*M:=by positivity
  have hc3':c*(44*10016*concentrationConstant*M)≤1:=(le_div_iff₀ hp).mp hc3
  have hσ := wickInitialAlpha_sigma_bound hr hrs hst C₀ hC hs c hc.le
  have hsmall:2*α*Real.sqrt R*(10016*concentrationConstant*σ)≤1:=by
    change α*Real.sqrt R*σ≤11*c*M at hσ
    calc
      _ = (2*10016*concentrationConstant)*(α*Real.sqrt R*σ):=by ring
      _ ≤ (2*10016*concentrationConstant)*(11*c*M):=mul_le_mul_of_nonneg_left hσ (by positivity)
      _ ≤ _ := by nlinarith only [hc3',show 0≤c*(44*10016*concentrationConstant*M) by positivity]
  have hK:1≤K:=actual_K_ge_one
  have hu:0<u:=concentrationU_pos hr K hK
  have hinv:u⁻¹=concentrationConstant*σ:=concentrationU_inv_scale hr K hK
  have hsmall':(2*α*Real.sqrt R)/u≤1:=by
    have hnonneg:0≤2*α*Real.sqrt R:=by positivity
    rw [div_eq_mul_inv,hinv]
    apply le_trans _ hsmall
    apply mul_le_mul_of_nonneg_left _ hnonneg
    rw [mul_assoc,←hinv]
    exact le_mul_of_one_le_left (inv_nonneg.mpr hu.le) (by norm_num)
  change 0<α ∧ α≤1 ∧ 2*α≤orderedRadius ∧ 2*α*Real.sqrt R≤u ∧
    2*α*Real.sqrt R*(10016*concentrationConstant*σ)≤1 ∧ _
  exact ⟨hα,by linarith,by linarith,(div_le_one hu).mp hsmall',hsmall,wickInitialAlpha_Hsmall hr hrs hst C₀ hC hs⟩

end YangEvenCuts
