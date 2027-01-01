import YangEvenCuts.TransportCorrelation
import YangEvenCuts.ConcentrationScale
namespace YangEvenCuts
set_option maxHeartbeats 350000

noncomputable def transportCorr (r s t:ℕ):ℝ:=
  -Real.sqrt ((r:ℝ)*s/(((s:ℝ)+t)*((r:ℝ)+t)))

theorem transportCorr_bound (r s t:ℕ) (hr:0<r) (hrs:r≤s) (hst:s≤t):
    |transportCorr r s t|≤1/2:=by
  have hr':0<(r:ℝ):=by exact_mod_cast hr
  have hrs':(r:ℝ)≤s:=by exact_mod_cast hrs
  have hst':(s:ℝ)≤t:=by exact_mod_cast hst
  unfold transportCorr
  rw [abs_neg,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact transport_correlation_half r s t hr' (hr'.trans_le hrs') hrs' hst'

theorem transport_particleR_formula (r s t:ℕ) (hr:0<r):
    let n:=r+s+t
    particleR n r=(r:ℝ)*(s+t:ℕ)/n ∧
    particleR n s=(s:ℝ)*(r+t:ℕ)/n ∧
    particleR n t=(t:ℝ)*(r+s:ℕ)/n:=by
  dsimp only
  have hn:0<((r+s+t:ℕ):ℝ):=by positivity
  unfold particleR
  push_cast
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

theorem transportCorr_covariance (r s t:ℕ) (hr:0<r) (hs:0 < s) (ht:0 < t):
    let n:=r+s+t
    let σ:=Real.sqrt (particleR n r)
    let τ:=Real.sqrt (particleR n s)
    transportCorr r s t*σ*τ= -(r:ℝ)*s/n:=by
  dsimp only
  let n:=r+s+t
  have hn:0<(n:ℝ):=by unfold n; positivity
  have hR:= (transport_particleR_formula r s t hr).1
  have hS:= (transport_particleR_formula r s t hr).2.1
  rw [hR,hS]
  unfold transportCorr
  let x:ℝ:=(r:ℝ)*s/(((s:ℝ)+t)*((r:ℝ)+t))
  let R:ℝ:=(r:ℝ)*(s+t:ℕ)/n
  let S:ℝ:=(s:ℝ)*(r+t:ℕ)/n
  change -Real.sqrt x*Real.sqrt R*Real.sqrt S=_
  have hx:0≤x:=by unfold x; positivity
  have hRp:0≤R:=by unfold R; positivity
  have hSp:0≤S:=by unfold S; positivity
  rw [neg_mul,neg_mul]
  have hsq:(Real.sqrt x*Real.sqrt R*Real.sqrt S)^2=((r:ℝ)*s/n)^2:=by
    rw [mul_pow,mul_pow,Real.sq_sqrt hx,Real.sq_sqrt hRp,Real.sq_sqrt hSp]
    unfold x R S n
    push_cast
    field_simp
    <;> ring
  have hpos:0≤Real.sqrt x*Real.sqrt R*Real.sqrt S:=by positivity
  have hrhs:0≤(r:ℝ)*s/n:=by positivity
  have he:Real.sqrt x*Real.sqrt R*Real.sqrt S=(r:ℝ)*s/n:=by nlinarith
  rw [he]
  ring

theorem transportCovariance_triangular (σ τ corr:ℝ) (hσ:0<σ) (hτ:0<τ) (hρ:|corr|≤1/2):
    let a:=σ
    let d:=corr*τ
    let g:=Real.sqrt (1-corr^2)*τ
    0<a ∧ 0<g ∧ a^2=σ^2 ∧ d^2+g^2=τ^2 ∧ a*d=corr*σ*τ:=by
  dsimp only
  have hh:corr^2≤1/4:=by
    rw [←sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hρ 2).trans_eq (by norm_num)
  have hp:0<1-corr^2:=by linarith
  refine ⟨hσ,mul_pos (Real.sqrt_pos.2 hp) hτ,rfl,?_,by ring⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt hp.le]
  ring
end YangEvenCuts
