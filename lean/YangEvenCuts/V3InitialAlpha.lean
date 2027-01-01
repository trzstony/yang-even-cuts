import YangEvenCuts.V3FullInduction
import YangEvenCuts.WickInitialEventual

namespace YangEvenCuts

noncomputable def v3InitialAlpha (p q:ℕ) (c:ℝ):ℝ :=
  c/Real.log ((p:ℝ)+2)*Real.sqrt ((p:ℝ)/q)

noncomputable def v3Initialc : ℝ := wickInitialc₀ 0 / 2

theorem v3Initialc_pos:0<v3Initialc:=div_pos (wickInitialc₀_pos 0) (by norm_num)

theorem v3Initialc_caps :
    v3Initialc≤1/2 ∧ v3Initialc≤orderedRadius/4 ∧
    v3Initialc*(88*10016*concentrationConstant)≤1 ∧ v3Initialc≤1/16 := by
  have he:wickInitialC₀ 0=1:=by
    unfold wickInitialC₀
    norm_num
  obtain ⟨h1,h2,h3,h4⟩:=wickInitialc₀_caps 0
  rw [he,mul_one] at h3 h4
  have h3':wickInitialc₀ 0*(44*10016*concentrationConstant)≤1:=
    (le_div_iff₀ (by have :=concentrationConstant_pos; positivity)).mp h3
  unfold v3Initialc
  have hr:=orderedRadius_pos
  refine ⟨by linarith,by linarith,?_,by norm_num at h4; linarith⟩
  nlinarith only [h3']

theorem v3InitialAlpha_pos {p q:ℕ} (hp:2≤p) (hpq:p≤q) {c:ℝ} (hc:0<c) :
    0<v3InitialAlpha p q c := by
  unfold v3InitialAlpha
  have hp0:0<(p:ℝ):=by positivity
  have hq0:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
  have hL:0<Real.log ((p:ℝ)+2):=by linarith [wickInitial_log_half hp]
  positivity

theorem v3InitialAlpha_le {p q:ℕ} (hp:2≤p) (hpq:p≤q) {c:ℝ} (hc:0≤c) :
    v3InitialAlpha p q c≤2*c := by
  have hq0:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
  have hL:=wickInitial_log_half hp
  have hL0:0<Real.log ((p:ℝ)+2):=by linarith
  have hs:Real.sqrt ((p:ℝ)/q)≤1:=by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    rw [one_pow,div_le_one hq0]
    exact_mod_cast hpq
  unfold v3InitialAlpha
  calc
    _≤c/Real.log ((p:ℝ)+2)*1:=mul_le_mul_of_nonneg_left hs (by positivity)
    _≤_:=by rw [mul_one]; apply (div_le_iff₀ hL0).mpr; nlinarith

theorem v3InitialAlpha_sqrt {p q:ℕ} (hp:0<p) (hpq:p≤q) (c:ℝ) :
    v3InitialAlpha p q c*Real.sqrt q=c*Real.sqrt p/Real.log ((p:ℝ)+2) := by
  have hq:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
  unfold v3InitialAlpha
  rw [mul_assoc,←Real.sqrt_mul (by positivity),div_mul_cancel₀ _ hq.ne']
  ring

theorem v3InitialAlpha_sigma {r s t:ℕ} (hr:0<r) (hrs:r≤s) (hst:s≤t) (c:ℝ) (hc:0≤c):
    let R:=particleR (r+s+t) s
    let K:=transferConstant (2*(r+s+t)) (2*r) (2*s) (2*t)
      (particleR (r+s+t) r) R (particleR (r+s+t) t)
    v3InitialAlpha (2*r) (2*s) c*Real.sqrt R*concentrationSigma r K≤22*c := by
  dsimp only
  let p:=2*r
  let q:=2*s
  let R:=particleR (r+s+t) s
  let K:=transferConstant (2*(r+s+t)) (2*r) (2*s) (2*t)
      (particleR (r+s+t) r) R (particleR (r+s+t) t)
  let α:=v3InitialAlpha p q c
  let L:=Real.log ((p:ℝ)+2)
  have hp:2≤p:=by unfold p; omega
  have hpq:p≤q:=by unfold p q; omega
  have hL:0<L:=by dsimp [L]; linarith [wickInitial_log_half hp]
  have hr':0<(r:ℝ):=by exact_mod_cast hr
  have hsr:0<Real.sqrt (r:ℝ):=Real.sqrt_pos.2 hr'
  have hα:0≤α:=by unfold α v3InitialAlpha; positivity
  have hσ:0≤concentrationSigma r K:=by
    unfold concentrationSigma
    exact div_nonneg (by linarith [Real.log_nonneg (show 1≤K from actual_K_ge_one)]) (Real.sqrt_nonneg _)
  have hR:Real.sqrt R≤Real.sqrt (q:ℝ):=Real.sqrt_le_sqrt particleR_middle_le_q
  have hroot:Real.sqrt (p:ℝ)≤2*Real.sqrt r:=by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hr'.le]
    unfold p
    push_cast
    linarith
  have hlog:5+Real.log (3*(r:ℝ))/2≤11*L:=wickInitial_log_ratio hr hp (by unfold p; exact le_rfl)
  change α*Real.sqrt R*concentrationSigma r K≤22*c
  calc
    _≤α*Real.sqrt (q:ℝ)*concentrationSigma r K:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hα) hσ
    _≤α*Real.sqrt (q:ℝ)*((5+Real.log (3*(r:ℝ))/2)/Real.sqrt r):=
      mul_le_mul_of_nonneg_left (actual_concentrationSigma_bound r s t hr hrs hst) (by positivity)
    _=(c*Real.sqrt p/L)*((5+Real.log (3*(r:ℝ))/2)/Real.sqrt r):=by rw [show α*Real.sqrt q=c*Real.sqrt p/L from v3InitialAlpha_sqrt (by omega) hpq c]
    _≤(c*(2*Real.sqrt r)/L)*((11*L)/Real.sqrt r):=by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hroot hc) hL.le
      · exact div_le_div_of_nonneg_right hlog hsr.le
      · exact hσ.trans (actual_concentrationSigma_bound r s t hr hrs hst)
      · positivity
    _=_:=by field_simp [hL.ne',hsr.ne']; ring

theorem v3InitialAlpha_Hsmall {r s t:ℕ} (hr:0<r) (hrs:r≤s) (hst:s≤t):
    16/(oneBodyGamma (slotFraction (r+s+t) r) (slotFraction (r+s+t) t))^2*
      (v3InitialAlpha (2*r) (2*s) v3Initialc)^2≤1 := by
  let p:=2*r
  let q:=2*s
  let γ:=oneBodyGamma (slotFraction (r+s+t) r) (slotFraction (r+s+t) t)
  let c:=v3Initialc
  let α:=v3InitialAlpha p q c
  have hp:2≤p:=by unfold p; omega
  have hpq:p≤q:=by unfold p q; omega
  have hq0:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
  have hr0:0<(r:ℝ):=by positivity
  have hc:0<c:=v3Initialc_pos
  have hα:0<α:=v3InitialAlpha_pos hp hpq hc
  have hL:=wickInitial_log_half hp
  have hL0:0<Real.log ((p:ℝ)+2):=by linarith
  have hg:(r:ℝ)/(q:ℝ)≤γ^2:=by dsimp [q,γ]; push_cast; exact wickInitial_gamma_lower hr hrs hst
  have hroot:Real.sqrt (p:ℝ)≤2*Real.sqrt r:=by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hr0.le]
    unfold p
    push_cast
    linarith
  have hroot':α*Real.sqrt q≤4*c*Real.sqrt r:=by
    unfold α
    rw [v3InitialAlpha_sqrt (by omega) hpq]
    apply (div_le_iff₀ hL0).mpr
    have h1:=mul_le_mul_of_nonneg_left hroot hc.le
    have h2:=mul_le_mul_of_nonneg_left hL (show 0≤4*c*Real.sqrt r by positivity)
    nlinarith only [h1,h2]
  have hs:=pow_le_pow_left₀ (show 0≤α*Real.sqrt q by positivity) hroot' 2
  simp only [mul_pow,Real.sq_sqrt hq0.le,Real.sq_sqrt hr0.le] at hs
  have hcap:16*c≤1:=by have :=v3Initialc_caps.2.2.2; linarith
  have hs2:=pow_le_pow_left₀ (show 0≤16*c by positivity) hcap 2
  change 16/γ^2*α^2≤1
  calc
    _≤16/((r:ℝ)/q)*α^2:=mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (div_pos hr0 hq0) hg) (sq_nonneg _)
    _=16*(α^2*q)/r:=by field_simp [hr0.ne',hq0.ne']
    _≤16*(4^2*c^2*r)/r:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) hr0.le
    _=(16*c)^2:=by field_simp [hr0.ne']; ring
    _≤_:=by simpa using hs2

theorem v3InitialAlpha_parameters {r s t:ℕ} (hr:0<r) (hrs:r≤s) (hst:s≤t):
    let R:=particleR (r+s+t) s
    let K:=transferConstant (2*(r+s+t)) (2*r) (2*s) (2*t)
      (particleR (r+s+t) r) R (particleR (r+s+t) t)
    let α:=v3InitialAlpha (2*r) (2*s) v3Initialc
    0<α ∧ α≤1 ∧ 2*α≤orderedRadius ∧
    2*α*Real.sqrt R≤concentrationU r K ∧
    2*α*Real.sqrt R*(10016*concentrationConstant*concentrationSigma r K)≤1 ∧
    16/(oneBodyGamma (slotFraction (r+s+t) r) (slotFraction (r+s+t) t))^2*α^2≤1 := by
  dsimp only
  let R:=particleR (r+s+t) s
  let K:=transferConstant (2*(r+s+t)) (2*r) (2*s) (2*t) (particleR (r+s+t) r) R (particleR (r+s+t) t)
  let c:=v3Initialc
  let α:=v3InitialAlpha (2*r) (2*s) c
  let σ:=concentrationSigma r K
  let u:=concentrationU r K
  have hc:0<c:=v3Initialc_pos
  have hα:0<α:=v3InitialAlpha_pos (by omega) (by omega) hc
  have hα2:α≤2*c:=v3InitialAlpha_le (by omega) (by omega) hc.le
  obtain ⟨hc1,hc2,hc3,hc4⟩:=v3Initialc_caps
  have hσ:=v3InitialAlpha_sigma hr hrs hst c hc.le
  have hsmall:2*α*Real.sqrt R*(10016*concentrationConstant*σ)≤1:=by
    change α*Real.sqrt R*σ≤22*c at hσ
    calc
      _=(2*10016*concentrationConstant)*(α*Real.sqrt R*σ):=by ring
      _≤(2*10016*concentrationConstant)*(22*c):=mul_le_mul_of_nonneg_left hσ (by have :=concentrationConstant_pos; positivity)
      _≤_:=by change c*(88*10016*concentrationConstant)≤1 at hc3
              nlinarith [show 0≤c*(88*10016*concentrationConstant) by have :=concentrationConstant_pos; positivity]
  have hK:1≤K:=actual_K_ge_one
  have hu:0<u:=concentrationU_pos hr K hK
  have hinv:u⁻¹=concentrationConstant*σ:=concentrationU_inv_scale hr K hK
  have hsmall':(2*α*Real.sqrt R)/u≤1:=by
    rw [div_eq_mul_inv,hinv]
    apply le_trans _ hsmall
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_assoc,←hinv]
    exact le_mul_of_one_le_left (inv_nonneg.mpr hu.le) (by norm_num)
  change 0<α ∧ α≤1 ∧ 2*α≤orderedRadius ∧ 2*α*Real.sqrt R≤u ∧ 2*α*Real.sqrt R*(10016*concentrationConstant*σ)≤1 ∧ _
  exact ⟨hα,by change c≤1/2 at hc1; linarith,by change c≤orderedRadius/4 at hc2; linarith,(div_le_one hu).mp hsmall',hsmall,v3InitialAlpha_Hsmall hr hrs hst⟩

end YangEvenCuts
