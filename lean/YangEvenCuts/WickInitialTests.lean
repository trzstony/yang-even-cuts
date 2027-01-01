import YangEvenCuts.FrameOneBodyMax
import YangEvenCuts.PairPerpBound
import YangEvenCuts.WickInitialExp
import YangEvenCuts.WickInitialNumeric

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {r s t:ℕ}
local notation "n" => r+s+t
local notation "d" => 2*(r+s+t)
local notation "q" => 2*s
local notation "X" => HilbertForm d (2*r)
local notation "Y" => HilbertForm d (2*s)
local notation "Z" => HilbertForm d (2*t)
local notation "R₁" => particleR n r
local notation "R₂" => particleR n s
local notation "R₃" => particleR n t
local notation "K" => transferConstant d (2*r) (2*s) (2*t) R₁ R₂ R₃
local notation "u" => concentrationU r K
local notation "σ" => concentrationSigma r K

attribute [local irreducible] expGram pairGram wickHTest wickWTest

theorem wickInitial_pair_perp (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (x:X) (y:Y) (z:Z) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:(volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re=maxVolume d (2*r) (2*s) (2*t))
    (i₀:Fin (Module.finrank ℂ (HilbertForm d 2))) (hi₀:i₀.val=0)
    (w:Form d 2) (hw:IsUnit w)
    (hp:inner (leadingPairForm R₂ (gradeEmbed (WithLp.ofLp y)) i₀) w=0) :
    ‖normalizedLower R₂ w (gradeEmbed (WithLp.ofLp y))‖≤10000*concentrationConstant*σ := by
  have hh := maximizing_triple_concentration hr hrs hst x y z hx hy hz he w hw (1:Fin 3)
  have hC (i:Fin (Module.finrank ℂ (HilbertForm d 2))) (hi:i≠i₀) :
      (pairGram_symmetric R₂ (gradeEmbed (WithLp.ofLp y))).eigenvalues rfl i≤
        (10000*concentrationConstant)^2*σ^2 := by
    have hn : 0 < i.val := by
      by_contra! h
      exact hi (Fin.ext (by omega))
    exact hh.2.2 i hn
  have he2 := pairGram_perp_normSq R₂ (gradeEmbed (WithLp.ofLp y)) i₀ _ w hw hp hC
  apply le_of_sq_le_sq
  · rw [mul_pow]
    exact he2
  · have hσ:0≤σ:=by
      unfold concentrationSigma
      exact div_nonneg (by linarith [Real.log_nonneg (show 1≤K from actual_K_ge_one)]) (Real.sqrt_nonneg _)
    exact mul_nonneg (by linarith [concentrationConstant_pos]) hσ

theorem wickLeadingCenter_exact (R:ℝ) (hR:0<R) (w:Form (2*n) 2) (f:PlaneFock n) :
    Real.sqrt (R*‖normalizedLower R w f‖^2)/Real.sqrt R=‖normalizedLower R w f‖ := by
  rw [Real.sqrt_mul hR.le,Real.sqrt_sq (norm_nonneg _),mul_comm,mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hR).ne']

theorem wickInitial_tests_explicit (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (x:X) (y:Y) (z:Z) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=(maxVolume d (2*r) (2*s) (2*t):ℂ))
    (i₀:Fin (Module.finrank ℂ (HilbertForm d 2))) (hi₀:i₀.val=0)
    (α:ℝ) (hα:0≤α)
    (hu:2*α*Real.sqrt R₂≤u)
    (hsmall:2*α*Real.sqrt R₂*(10016*concentrationConstant*σ)≤1)
    (hHsmall:16/(oneBodyGamma (slotFraction n r) (slotFraction n t))^2*α^2≤1)
    (hbig:Real.exp 5≤(q:ℝ)) (hbig':24*Real.exp 1≤(q:ℝ)) :
    let f:=gradeEmbed (WithLp.ofLp y)
    let w₀:=leadingPairForm R₂ f i₀
    let μ:=‖normalizedLower R₂ w₀ f‖^2
    ∀ Q∈wickPhysicalTests (slotFraction n s) α R₂ μ w₀,‖Q f‖≤(q:ℝ)^2 := by
  dsimp only
  intro Q hQ
  have hq:1≤(q:ℝ):=by exact_mod_cast (show 1≤q by omega)
  have hR:0<R₂:=actual_slotR_pos hr hrs hst (1:Fin 3)
  have hσ:0≤σ:=by unfold concentrationSigma; exact div_nonneg (by linarith [Real.log_nonneg (show 1≤K from actual_K_ge_one)]) (Real.sqrt_nonneg _)
  have hreal:(volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re=maxVolume d (2*r) (2*s) (2*t):=by rw [he,Complex.ofReal_re]
  have hW (w:Form d 2) (hw:IsUnit w) (c δ:ℝ)
      (hδ:δ≤10000*concentrationConstant*σ)
      (hc:|‖normalizedLower R₂ w (gradeEmbed (WithLp.ofLp y))‖-c/Real.sqrt R₂|≤δ) :
      ‖wickWTest w α c (gradeEmbed (WithLp.ofLp y))‖≤(q:ℝ)^2:=by
    have hh:=wickWTest_from_concentration hr hrs hst x y z hx hy hz hreal w hw α c δ hα hu hc
    have hm:2*α*Real.sqrt R₂*(16*concentrationConstant*σ+δ)≤1:=by
      apply le_trans _ hsmall
      gcongr
      linarith
    apply le_of_sq_le_sq _ (by positivity)
    exact hh.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm) (by norm_num)).trans
      (hbig'.trans (by nlinarith [pow_le_pow_right₀ hq (show 1≤(4:ℕ) by norm_num)])))
  rcases hQ with ⟨H,hH,hHn,rfl⟩|⟨w,hw,heq,rfl⟩|⟨w,hw,hperp,rfl⟩
  · have hh:=wickHTest_maximizer_bound hr (hr.trans_le hrs) ((hr.trans_le hrs).trans_le hst) (hrs.trans hst) x y z hx hy hz he H hH hHn α
    dsimp only at hh
    have hrq:(3:ℝ)*(r:ℝ)≤(q:ℝ)^2:=by
      push_cast
      have hsr:(r:ℝ)≤s:=by exact_mod_cast hrs
      have hs:(1:ℝ)≤s:=by exact_mod_cast (show 1≤s by omega)
      nlinarith
    have hroot:Real.sqrt (3*(r:ℝ))≤(q:ℝ):=by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,hrq⟩
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ _ := hh
      _ ≤ (Real.exp 4*Real.sqrt (3*(r:ℝ)))*Real.exp 1 :=
        mul_le_mul (wickInitial_envelope_bound r s t hr hrs hst) (Real.exp_le_exp.mpr hHsmall) (Real.exp_pos _).le (by positivity)
      _ ≤ Real.exp 5*(q:ℝ) := by
        rw [show (Real.exp 4*Real.sqrt (3*(r:ℝ)))*Real.exp 1=(Real.exp 4*Real.exp 1)*Real.sqrt (3*(r:ℝ)) by ring,←Real.exp_add]
        have hnum:(4:ℝ)+1=5:=by norm_num
        rw [hnum]
        exact mul_le_mul_of_nonneg_left hroot (Real.exp_pos _).le
      _ ≤ (q:ℝ)^2 := by nlinarith [mul_le_mul_of_nonneg_right hbig (show 0≤(q:ℝ) by positivity)]
      _ ≤ ((q:ℝ)^2)^2 := by nlinarith [pow_le_pow_right₀ hq (show 2≤(4:ℕ) by norm_num)]
  · subst w
    apply hW _ hw _ 0
    · exact mul_nonneg (by linarith [concentrationConstant_pos]) hσ
    · rw [wickLeadingCenter_exact R₂ hR,sub_self,abs_zero]
  · apply hW w hw 0 (10000*concentrationConstant*σ) le_rfl
    rw [zero_div,sub_zero,abs_of_nonneg (norm_nonneg _)]
    exact wickInitial_pair_perp hr hrs hst x y z hx hy hz hreal i₀ hi₀ w hw hperp

end
end YangEvenCuts
