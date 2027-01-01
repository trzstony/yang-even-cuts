import YangEvenCuts.InverseDeficitRate
import YangEvenCuts.InverseReturnSymmetry
import YangEvenCuts.InverseRecoveryScale
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 1000000
variable {n:ℕ}

theorem inverseFirst_recovery (u θ r η C K:ℝ) (x y:PlaneFock n)
    (hu:0<u) (hθ:0<θ) (hπ:θ<Real.pi/2) (ht:1/4≤Real.cos θ^2)
    (hx:InverseFixedParity 0 x) (hy:InverseFixedParity 0 y)
    (hnx:‖x‖=1) (hny:‖y‖=1) (hd:0<n)
    (hr:1≤r) (hη:0<η) (hη1:η≤1) (hC:0≤C) (hK:0≤K)
    (hmean:min (Real.sin θ^2) (Real.cos θ^2)*inverseDegreeMean y≤C*r)
    (hnear:1-(inverseL u (Real.cos θ/Real.sin θ) x y)^4≤K*r^(-η)):
    let v:=Real.cos θ/Real.sin θ
    let D:=max 1 (2^32*K*(1+Real.log (2+C)+12/η)^3)
    ∃ g:PlaneFock n,g∈inversePairedSet n ∧ InverseFixedParity 0 g ∧ ‖g‖=1 ∧
      ‖inverseH (Real.sin θ) (Real.cos θ) y-inverseH (Real.sin θ) (Real.cos θ) g‖^2≤24*D*r^(-η/2) ∧
      |(inverseL u v x y)^2-(inverseL u v x g)^2|≤Real.sqrt (24*D*r^(-η/2)):=by
  let v:=Real.cos θ/Real.sin θ
  let B:=min (Real.sin θ^2) (Real.cos θ^2)
  let Δ:=1-inverseP y B
  let D:=max 1 (2^32*K*(1+Real.log (2+C)+12/η)^3)
  have hs:0<Real.sin θ:=Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hc:0<Real.cos θ:=Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hπ⟩
  have hv:0<v:=div_pos hc hs
  have hye:IsEvenFock y:=by
    intro S he
    apply hy
    simpa [Nat.even_iff] using he
  obtain ⟨hB,hBhalf,hU⟩:=inverseReturn_small_angle y hye θ hθ hπ
  change 0<B at hB
  change B≤1/2 at hBhalf
  change majoranaRotationReturn y (Real.arcsin (Real.sqrt B))=majoranaRotationReturn y θ at hU
  have hparams:=rotation_angle_parameters θ hθ hπ.le
  change v/dilationG v=Real.cos θ ∧ (dilationG v)⁻¹=Real.sin θ at hparams
  have HH:=inverseH_real_return v y 0 hy
  have H:=inverseL_four_le_return u v hu hv x y hx hy hnx.le
  have hret:majoranaRotationReturn y θ=‖inverseH (dilationG v)⁻¹ (v/dilationG v) y‖^2:=by
    rw [majoranaRotationReturn_physical y θ hθ hπ.le]
    exact congrArg Complex.re HH
  have hdef:0≤Δ:=sub_nonneg.mpr (inverseP_bounds y hny B hB.le).2.1
  have hM:0 ≤ inverseDegreeMean y:=Finset.sum_nonneg (fun S _=>mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hdr:Δ≤D*r^(-η/2):=inverse_deficit_rate r η C K Δ (B*inverseDegreeMean y)
    (majoranaRotationReturn y θ) hr hη hη1 hC hK hdef (mul_nonneg hB.le hM) hmean (by linarith only [hnear,H,hret]) (fun hΔ=>by
      have H:=inverse_angle_estimate y hny hy hd B hB hBhalf hΔ
      rwa [hU] at H)
  have hlog:=inverse_recovery_log_scale (Real.sin θ) (Real.cos θ) hs hc ht (Real.sin_sq_add_cos_sq θ)
  obtain ⟨g,hg,hge,hgn,hdis⟩:=inversePaired_recovery y hny hy hd B θ hB hBhalf hθ hπ hlog
  change ‖inverseH (Real.sin θ) (Real.cos θ) y-inverseH (Real.sin θ) (Real.cos θ) g‖^2 ≤ 24*Δ at hdis
  have hh:‖inverseH (Real.sin θ) (Real.cos θ) y-inverseH (Real.sin θ) (Real.cos θ) g‖^2≤24*D*r^(-η/2):=by
    exact hdis.trans (by linarith only [hdr])
  have hstab:=inverseL_stability u v hu hv x y g hx hy hge hnx.le
  rw [hparams.1,hparams.2] at hstab
  refine ⟨g,hg,hge,hgn,hh,hstab.trans ?_⟩
  exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) ((by norm_num : 0 ≤ (1:ℝ)).trans (le_max_left _ _))) (Real.rpow_nonneg (by linarith) _))).2 hh

end YangEvenCuts
