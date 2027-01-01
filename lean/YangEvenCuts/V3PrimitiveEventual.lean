import YangEvenCuts.V3InitialEventual
import YangEvenCuts.V3InitialRMS
import YangEvenCuts.WickPrimitiveEventual
namespace YangEvenCuts
open scoped BigOperators
theorem v3B_bounds {p q S μ:ℝ} (hp:1≤p) (hq:1≤q) (hS₁:q/4≤S) (hS₂:S≤q/2)
    (_hμ:0≤μ) (hμ₂:μ≤2) :
    q/4≤2*S*wickTau p μ ∧ 2*S*wickTau p μ≤3*q := by
  have hS:0≤S:=by linarith
  have hτ₁:1/2≤wickTau p μ:=by unfold wickTau; linarith [le_max_left (1/2:ℝ) (max (Real.sqrt μ) μ),Real.rpow_nonneg (show 0≤p by linarith) (-(1/100:ℝ))]
  have hτ₂:wickTau p μ≤3:=by
    have hs:Real.sqrt μ≤2:=Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    have hpow:p^(-(1/100:ℝ))≤1:=by
      calc
        _ ≤ p^0:=Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
        _ = 1:=Real.rpow_zero _
    unfold wickTau
    linarith [max_le (by norm_num : (1/2:ℝ)≤2) (max_le hs hμ₂),hpow]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hτ₁ hS,mul_le_mul_of_nonneg_left hτ₂ hS]


theorem v3Primitive_bound_eventual :
    ∃ r₀:ℕ,1 ≤ r₀  ∧  ∀ (r s t:ℕ),r₀ ≤ r → r ≤ s → s ≤ t → 
      ∀ (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s)) (z:HilbertForm (2*(r+s+t)) (2*t)),
      ‖x‖=1 → ‖y‖=1 → ‖z‖=1 → 
      volume3 (r:=r) (s:=s) (t:=t) (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=(maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):ℂ) → 
      ∃ i₀:Fin (Module.finrank ℂ (HilbertForm (2*(r+s+t)) 2)), i₀.val=0  ∧ 
      let f:=WithLp.ofLp y
      let w₀:=leadingPairForm (particleR (r+s+t) s) (gradeEmbed f) i₀
      let μ:=‖normalizedLower (particleR (r+s+t) s) w₀ (gradeEmbed f)‖^2
      ∀ j:ℕ,1 ≤ j → j ≤ wickJ (2*r) → 
      ‖primitiveProjection (2*(r+s+t)) j (primitiveGramPower f j)‖^2 ≤ 
        (2*particleR (r+s+t) s*wickTau (2*r:ℕ) μ)^j/(j.factorial:ℝ) := by
  obtain ⟨r₁,hr₁,hclass⟩:=v3Initial_class_eventual
  obtain ⟨r₂,hr₂,hcut⟩:=wickInitial_eventual_cutoff
  obtain ⟨Q,hQ⟩:=v3Initial_rms_eventual v3Initialc v3Initialc_pos
  refine ⟨r₁+r₂+Q,by omega,?_⟩
  intro r s t hr hrs hst x y z hx hy hz he
  have hr0:0<r:=by omega
  obtain ⟨i₀,hi₀,hα,hα',hαR,hw,hclass'⟩:=hclass r s t (by omega) hrs hst x y z hx hy hz he
  obtain ⟨_,_,hlarge⟩:=hcut r r (by omega) le_rfl
  refine ⟨i₀,hi₀,?_⟩
  dsimp only
  let n:=r+s+t
  let p:=2*r
  let q:=2*s
  let f:Form (2*n) q:=WithLp.ofLp y
  let b:=slotFraction n s
  let S:=particleR n s
  let w:=leadingPairForm S (gradeEmbed f) i₀
  let μ:=‖normalizedLower S w (gradeEmbed f)‖^2
  let α:=v3InitialAlpha p q v3Initialc
  let B:=2*S*wickTau p μ
  have hp:2≤p:=by unfold p; omega
  have hpq:p≤q:=by unfold p q; omega
  have hq:2 ≤ q:=by unfold q; omega
  have hf:IsUnit f:=by unfold IsUnit f; rw [←hilbertForm_normSq,hy,one_pow]
  have hf1:‖gradeEmbed f‖=1:=by have h:=gradeEmbed_norm f; rw [show normSq f=1 from hf] at h; nlinarith [norm_nonneg (gradeEmbed f)]
  have hμ:0 ≤ μ:=by unfold μ; positivity
  have hμ2:μ ≤ 2:=leadingPair_mu_le_two hr0 hrs hst f hf i₀
  obtain ⟨hS1,hS2⟩:=particleR_middle_bounds hr0 hrs hst
  obtain ⟨hb,hb',hd⟩:=wickInitial_b_params hr0 hrs hst
  obtain ⟨hbd,hS⟩:=wickMiddle_parameter_eq (s:=s) (t:=t) hr0
  have hd' : b^2*(2*(n:ℝ))≤q:=by simpa only [b,n,q,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using hd
  have hbd' : b*(2*(n:ℝ))=q:=by simpa only [b,n,q,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using hbd
  have hS' : 2*S=b*(1-b)*(2*(n:ℝ)):=by simpa only [b,S,n,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using hS
  have hD:=hQ p q (by unfold p; omega) hp hpq
  obtain ⟨hBq,hBupper⟩:=v3B_bounds (show (1:ℝ)≤p by exact_mod_cast (show 1≤p by omega)) (show 1 ≤ (q:ℝ) by exact_mod_cast (show 1 ≤ q by omega)) hS1 hS2 hμ hμ2
  have hB:(wickJ p:ℝ) ≤ B:=(wickJ_quarter hp hlarge).trans ((by exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hpq) (by norm_num) : (p:ℝ)/4≤(q:ℝ)/4).trans hBq)
  have hB0:0<B:=by
    have hq0:0<(q:ℝ):=by positivity
    linarith
  intro j hj hjJ
  have hJ:1 ≤ wickJ p:=(wickStableNumeric hp hlarge).1
  have hW:=v3Physical_full_induction b B α S μ w hp hpq hlarge hb hb' hd hbd hS hα hα' hαR hB hBq hBupper rfl hS1 hS2 hμ hμ2 hD hw
      j hj hjJ (gradeEmbed f) (hclass' j hjJ) (2*j) le_rfl
  have hjq:j ≤ q:=by
    change j ≤ wickJ p at hjJ
    have :=(wickStableNumeric hp hlarge).2.1
    omega
  exact wickPrimitive_bound_power b B hB0 (wickJ p) hJ f hf1 hjq hW


end YangEvenCuts
