import YangEvenCuts.V3CrudeBound
import YangEvenCuts.WickStableNumeric
namespace YangEvenCuts

noncomputable def v3CrudeK (p J:ℕ) : ℝ := (p:ℝ)^(3*J)

theorem v3CrudeK_ge_one (p J:ℕ) (hp:1≤p):1≤v3CrudeK p J:=one_le_pow₀ (by exact_mod_cast hp)

/-- Uniform in the larger exterior degree q, even after a commutator
reduces the coefficient degree. -/
theorem v3_wick_normalized_action {d a h p q:ℕ} (b B:ℝ)
    (hp:2≤p) (hpq:p≤q) (hlarge:600002≤(p:ℝ)^(1/1000:ℝ))
    (hB:(q:ℝ)/4≤B) (hb:0≤b) (hb':b≤1) (hd:b^2*(d:ℝ)≤q)
    (hh:h≤a) (ha:a≤2*wickJ p)
    (v:Form (d+d) h) (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeLE (2*q) ξ):
    ‖wickFock b (gradeEmbed v) ξ‖ ≤
      (v3CrudeK p (wickJ p))*wickT B (wickJ p) a*‖gradeEmbed v‖*‖ξ‖ := by
  let J:=wickJ p
  have hJ:1≤J:=(wickStableNumeric hp hlarge).1
  have hJr:(J:ℝ)≤(p:ℝ)^(1/1000:ℝ):=Nat.floor_le (by positivity)
  have hp1:1≤(p:ℝ):=by exact_mod_cast (show 1≤p by omega)
  have hp0:0<(p:ℝ):=by positivity
  have hq1:1≤(q:ℝ):=by exact_mod_cast (show 1≤q by omega)
  have hmargin:(2*J)*(2*J+1)≤q:=by
    have hm:(2*(J:ℝ))*(2*(J:ℝ)+1)≤(p:ℝ):=by
      let x:ℝ:=(p:ℝ)^(1/1000:ℝ)
      have hx:0≤x:=by dsimp [x]; positivity
      have hxl:600002≤x:=hlarge
      calc
        _≤(2*x)*(2*x+1):=by gcongr
        _≤x^3:=by nlinarith [mul_nonneg (show 0≤x-6 by linarith) (sq_nonneg x)]
        _=(p:ℝ)^(3/1000:ℝ):=by rw [←Real.rpow_natCast,←Real.rpow_mul hp0.le]; norm_num
        _≤(p:ℝ)^1:=Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
        _=_:=Real.rpow_one _
    exact (by exact_mod_cast hm : (2*J)*(2*J+1)≤p).trans hpq
  have h100:100*(J:ℝ)≤p:=by
    calc
      _≤(p:ℝ)^(1/1000:ℝ)*(p:ℝ)^(1/1000:ℝ):=by gcongr; linarith
      _=(p:ℝ)^(2/1000:ℝ):=by rw [←Real.rpow_add hp0]; norm_num
      _≤(p:ℝ)^1:=Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
      _=_:=Real.rpow_one _
  have h4:4*(J:ℝ)≤p:=by linarith [show (0:ℝ)≤J by positivity]
  have hpoly:(100*(J:ℝ))^(2*J)*Real.sqrt ((4*(J:ℝ))^J)≤(p:ℝ)^(3*J):=by
    have hs:Real.sqrt ((4*(J:ℝ))^J)≤(p:ℝ)^J:=by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      calc
        _≤(p:ℝ)^J:=pow_le_pow_left₀ (by positivity) h4 _
        _≤((p:ℝ)^J)^2:=by nlinarith [one_le_pow₀ hp1 (n:=J)]
    calc
      _≤(p:ℝ)^(2*J)*(p:ℝ)^J:=by gcongr
      _=_:=by rw [←pow_add,show 2*J+J=3*J by omega]
  have hT:0<wickT B J a:=wickT_pos (by linarith) hJ _
  have hrat:=v3_normalized_ratio B q J h a hq1 hB hJ hh ha
  have hs: v3CrudeScale q J h≤v3CrudeK p J*wickT B J a:=
    (div_le_iff₀ hT).mp (hrat.trans hpoly)
  exact (v3_wickFock_crude_bound b (by omega) hJ (hh.trans ha) hmargin hb hb' hd v ξ hξ).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (norm_nonneg _)) (norm_nonneg _))

end YangEvenCuts
