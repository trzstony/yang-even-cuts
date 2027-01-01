import YangEvenCuts.TransportRoundedMass
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Set
set_option maxHeartbeats 500000

theorem transportCenteredDensity_pos (r s t x y:ℝ) (hr:0<r) (hs:0 < s) (ht:0 < t):
    0<transportCenteredDensity r s t x y:=by unfold transportCenteredDensity; positivity

theorem transport_hat_weighted_integrable (D:ℝ×ℝ→ℝ) (hD:Continuous D) (l j:ℤ):
    Integrable (fun p:ℝ×ℝ=>D p*(transportHat l p.1*transportHat j p.2)) volume:=by
  apply Continuous.integrable_of_hasCompactSupport (hD.mul ((transportHat_continuous l).comp continuous_fst |>.mul ((transportHat_continuous j).comp continuous_snd)))
  have hC:IsCompact (Icc ((l:ℝ)-1) ((l:ℝ)+1) ×ˢ Icc ((j:ℝ)-1) ((j:ℝ)+1)):=isCompact_Icc.prod isCompact_Icc
  apply HasCompactSupport.of_support_subset_isCompact hC
  intro p hp
  have hl:transportHat l p.1≠0:=by
    intro he; apply hp; simp [he]
  have hj:transportHat j p.2≠0:=by
    intro he; apply hp; simp [he]
  exact ⟨Ioc_subset_Icc_self (transportHat_support l hl),Ioc_subset_Icc_self (transportHat_support j hj)⟩

theorem transport_rounded_hat_local (r s t:ℝ) (hr:0<r) (hs:0 < s) (ht:0 < t) (l j:ℤ):
    let B:=((2*|(l:ℝ)|+1)/r+(2*|(j:ℝ)|+1)/s+2*(2*|(l:ℝ)+(j:ℝ)|+2)/t)/2
    |(∫ p:ℝ×ℝ,transportCenteredDensity r s t p.1 p.2*(transportHat l p.1*transportHat j p.2))-
      transportCenteredDensity r s t l j|≤transportCenteredDensity r s t l j*(B*Real.exp B):=by
  dsimp only
  let B:=((2*|(l:ℝ)|+1)/r+(2*|(j:ℝ)|+1)/s+2*(2*|(l:ℝ)+(j:ℝ)|+2)/t)/2
  let D:=fun p:ℝ×ℝ=>transportCenteredDensity r s t p.1 p.2
  let A:=transportCenteredDensity r s t l j
  let w:=fun p:ℝ×ℝ=>transportHat l p.1*transportHat j p.2
  have hB:0≤B:=by unfold B; positivity
  have hA:0<A:=transportCenteredDensity_pos r s t l j hr hs ht
  have hw:∀ p,0≤w p:=fun p=>mul_nonneg (transportHat_nonneg l p.1) (transportHat_nonneg j p.2)
  have hi:Integrable (fun p=>D p*w p) volume:=transport_hat_weighted_integrable D (transportCenteredDensity_continuous r s t) l j
  have hwI:Integrable w volume:=by
    simpa [w] using transport_hat_weighted_integrable (fun _:ℝ×ℝ=>1) continuous_const l j
  have hw1:(∫ p,w p)=1:=transportHat_product_integral l j
  have hIw:Integrable (fun p=>A*w p) volume:=hwI.const_mul A
  have he:(∫ p,D p*w p)-A=∫ p,(D p-A)*w p:=by
    rw [show (fun p=>(D p-A)*w p)=(fun p=>D p*w p-A*w p) by funext p; ring,
      integral_sub hi hIw,integral_const_mul,hw1,mul_one]
  change |(∫ p,D p*w p)-A|≤A*(B*Real.exp B)
  rw [he,←Real.norm_eq_abs]
  have hbound: ∀ p,‖(D p-A)*w p‖≤(A*(B*Real.exp B))*w p:=by
    intro p
    by_cases hz:w p=0
    · simp [hz]
    · have h₁:transportHat l p.1≠0:=by intro h; apply hz; simp [w,h]
      have h₂:transportHat j p.2≠0:=by intro h; apply hz; simp [w,h]
      have hx:=transportHat_support l h₁
      have hy:=transportHat_support j h₂
      have hxl:|p.1-(l:ℝ)|≤1:=abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
      have hyl:|p.2-(j:ℝ)|≤1:=abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
      have hlog:=transport_density_log_variation r s t p.1 p.2 l j hr hs ht hxl hyl
      have hD:=transportCenteredDensity_pos r s t p.1 p.2 hr hs ht
      have hrel:=transport_log_relative (D p) A B hD hA hB hlog
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hw p)]
      exact mul_le_mul_of_nonneg_right hrel (hw p)
  have hI:Integrable (fun p=>(D p-A)*w p) volume:=by
    have he:(fun p=>(D p-A)*w p)=(fun p=>D p*w p-A*w p):=by funext p; ring
    rw [he]
    exact hi.sub hIw
  apply (norm_integral_le_integral_norm _).trans
  have hh:=integral_mono hI.norm (hwI.const_mul (A*(B*Real.exp B))) hbound
  rw [integral_const_mul,hw1,mul_one] at hh
  exact hh
end YangEvenCuts
