import YangEvenCuts.TransportHeatScale
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

theorem transport_floor_window (K σ:ℝ) (h:1≤K*σ):
    K*σ≤(⌊2*K*σ⌋:ℤ):=by
  have hh:=Int.lt_floor_add_one (2*K*σ)
  linarith

theorem transport_paper_heat (r s t:ℕ) (hr:3≤r) (hrs:r≤s) (hst:s≤t) (hrlog:Real.exp 1≤(r:ℝ))
    (w:Form (2*(r+s+t)) 2) (x y z:PlaneFock (r+s+t)) (ρmax:ℝ)
    (H:TransportGridData w x y z r s t
      ⌊2*transportK r*Real.sqrt (particleR (r+s+t) r)⌋
      ⌊2*transportK r*Real.sqrt (particleR (r+s+t) s)⌋
      (12*transportK r*Real.sqrt (particleR (r+s+t) r))
      (12*transportK r*Real.sqrt (particleR (r+s+t) s))
      (12*transportK r*Real.sqrt (particleR (r+s+t) t))
      ((r:ℝ)^(-(1/1200:ℝ))) ρmax):
    let n:=r+s+t
    let σ:=Real.sqrt (particleR n r)
    let τ:=Real.sqrt (particleR n s)
    let corr:=transportCorr r s t
    let a:=σ
    let d:=corr*τ
    let g:=Real.sqrt (1-corr^2)*τ
    let m₁:ℤ:=⌊2*transportK r*σ⌋
    let m₂:ℤ:=⌊2*transportK r*τ⌋
    ‖transportGridHeatIntegral w x y z r s t m₁ m₂ a d g 1-
        transportGrid (b:=r) (c:=s) (e:=t) w x y z m₁ m₂ 0 0 (fun _=>1)‖≤
      1100*transportHeatConstant*ρmax*(r:ℝ)^(-(1/4000:ℝ)):=by
  dsimp only
  let n:=r+s+t
  let σ:=Real.sqrt (particleR n r)
  let τ:=Real.sqrt (particleR n s)
  let υ:=Real.sqrt (particleR n t)
  let corr:=transportCorr r s t
  let a:=σ
  let d:=corr*τ
  let g:=Real.sqrt (1-corr^2)*τ
  let K:=transportK r
  let eps:ℝ:=(r:ℝ)^(-(1/1200:ℝ))
  let m₁:ℤ:=⌊2*K*σ⌋
  let m₂:ℤ:=⌊2*K*τ⌋
  have hr0:0<r:=by omega
  have hr':0<(r:ℝ):=by exact_mod_cast hr0
  have hr1:1≤(r:ℝ):=by exact_mod_cast (show 1≤r by omega)
  have hr3:3≤(r:ℝ):=by exact_mod_cast hr
  have horder:=particleR_order hrs hst hr0
  have hR:0<particleR n r:=by linarith only [horder.1,hr']
  have hS:0<particleR n s:=hR.trans_le horder.2.1
  have hT:0<particleR n t:=hS.trans_le horder.2.2
  have hσ:0<σ:=Real.sqrt_pos.2 hR
  have hτ:0<τ:=Real.sqrt_pos.2 hS
  have hσ1:1≤σ:=by
    have h:1≤particleR n r:=by linarith only [horder.1,hr3]
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h
  have hτυ:τ≤υ:=Real.sqrt_le_sqrt horder.2.2
  have hστ:σ≤τ:=Real.sqrt_le_sqrt horder.2.1
  have hτ1:1≤τ:=hσ1.trans hστ
  have hK:20≤K:=transportK_lower r hrlog
  have hK0:0≤K:=by linarith
  have hK2:1≤K^2/4:=by nlinarith
  have he:0<eps:=Real.rpow_pos_of_pos hr' _
  have he1:eps≤1:=by unfold eps; rw [←Real.rpow_zero (r:ℝ)]; exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
  have hρ:|corr|≤1/2:=transportCorr_bound r s t hr0 hrs hst
  obtain ⟨ha,hg,haσ,hdτ,hc⟩:=transportCovariance_triangular σ τ corr hσ hτ hρ
  have hm₁:K*σ≤(m₁:ℝ):=transport_floor_window K σ (by nlinarith [mul_le_mul hK hσ1 (by norm_num:0≤(1:ℝ)) hK0])
  have hm₂:K*τ≤(m₂:ℝ):=transport_floor_window K τ (by nlinarith [mul_le_mul hK hτ1 (by norm_num:0≤(1:ℝ)) hK0])
  have hh:=transportGrid_heat_integrated w x y z H a d g K σ τ υ corr ha.ne' hg.ne' hK0 hK2 he he1 hσ hτ
    (hστ.trans hτυ) hτυ (Real.sq_sqrt hR.le).symm (Real.sq_sqrt hS.le).symm (Real.sq_sqrt hT.le).symm
    rfl rfl rfl haσ hdτ hc hρ hm₁ hm₂
  change ‖_‖≤_ at hh
  apply hh.trans
  have hrate:=mul_le_mul_of_nonneg_right (transport_heat_rate r (by omega) (by linarith [hK])) H.hρ
  try dsimp only at hrate
  convert hrate using 1 <;> ring
end YangEvenCuts
