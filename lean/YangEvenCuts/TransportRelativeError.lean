import YangEvenCuts.TransportMultinomialLocal
namespace YangEvenCuts
open Set
set_option maxHeartbeats 400000
theorem transport_exp_relative (x B:ℝ) (hB:0≤B) (hx:|x|≤B):
    |Real.exp x-1|≤Real.exp B*|x|:=by
  have hx':x∈Icc (-B) B:=abs_le.mp hx
  have hzero:(0:ℝ)∈Icc (-B) B:=⟨by linarith,hB⟩
  have hder (t:ℝ) (ht:t∈Icc (-B) B):DifferentiableAt ℝ Real.exp t:=(Real.hasDerivAt_exp t).differentiableAt
  have hb (t:ℝ) (ht:t∈Icc (-B) B):‖deriv Real.exp t‖≤Real.exp B:=by
    rw [(Real.hasDerivAt_exp t).deriv,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr ht.2
  have hm:‖Real.exp x-Real.exp 0‖≤Real.exp B*‖x-0‖:=
    (convex_Icc (-B) B).norm_image_sub_le_of_norm_deriv_le hder hb hzero hx'
  simpa [Real.norm_eq_abs] using hm

theorem transport_log_relative (a g B:ℝ) (ha:0<a) (hg:0<g) (hB:0≤B)
    (h:|Real.log a-Real.log g|≤B):
    |a-g|≤g*(B*Real.exp B):=by
  have h₀:=transport_exp_relative (Real.log a-Real.log g) B hB h
  have he:Real.exp (Real.log a-Real.log g)=a/g:=by
    rw [Real.exp_sub,Real.exp_log ha,Real.exp_log hg]
  rw [he] at h₀
  have he':a-g=g*(a/g-1):=by field_simp
  rw [he',abs_mul,abs_of_pos hg]
  apply mul_le_mul_of_nonneg_left _ hg.le
  exact h₀.trans ((mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)).trans_eq (by ring))

theorem transport_multinomial_relative (r s t h i j:ℕ)
    (hr:0<r) (hs:0<s) (ht:0<t) (hh:0<h) (hi:0 < i) (hj:0<j)
    (hn:r+s+t=h+i+j)
    (hl₁:|(h:ℝ)-r|≤(r:ℝ)/2) (hl₂:|(i:ℝ)-s|≤(s:ℝ)/2) (hl₃:|(j:ℝ)-t|≤(t:ℝ)/2):
    let n:=r+s+t
    let l₁:ℝ:=(h:ℝ)-r
    let l₂:ℝ:=(i:ℝ)-s
    let l₃:ℝ:=(j:ℝ)-t
    let B:=1/(12*(n:ℝ))+1/(12*(h:ℝ))+1/(12*(i:ℝ))+1/(12*(j:ℝ))+
        (|l₁| /r+|l₂| /s+|l₃| /t)+2*(|l₁|^3/(r:ℝ)^2+|l₂|^3/(s:ℝ)^2+|l₃|^3/(t:ℝ)^2)
    |transportMultinomialMass r s t h i j-transportLocalDensity r s t h i j|≤
      transportLocalDensity r s t h i j*(B*Real.exp B):=by
  dsimp only
  apply transport_log_relative _ _ _ (transportMultinomialMass_pos r s t h i j hr hs ht)
    (transportLocalDensity_pos r s t h i j hr hs ht) (by positivity)
  exact transport_multinomial_log_local r s t h i j hr hs ht hh hi hj hn hl₁ hl₂ hl₃
end YangEvenCuts
