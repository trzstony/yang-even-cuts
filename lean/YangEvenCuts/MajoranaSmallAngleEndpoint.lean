import YangEvenCuts.MajoranaSmallAngleSelection

namespace YangEvenCuts
open scoped BigOperators

theorem smallAngle_log_bound (r P L u:ℝ) (hr:1≤r) (hL:1≤L) (hP:L≤P) (hP2:P≤4*r)
    (hu:Real.exp (-8)/(3*r)≤u) (hu1:u≤1) :
    -(160:ℝ)*Real.log (2*r+2)^2≤2*(Real.log (P/L)+6)*Real.log u := by
  let B:=Real.log (2*r+2)
  let A:=Real.log (P/L)
  have hrp:0<r:=by linarith
  have hLp:0<L:=by linarith
  have hPp:0<P:=hLp.trans_le hP
  have hup:0<u:=(div_pos (Real.exp_pos _) (by positivity)).trans_le hu
  have hlog2:1/2≤Real.log 2:=by
    have hh:=Real.one_sub_inv_le_log_of_pos (by norm_num:0<(2:ℝ))
    norm_num at hh ⊢
    exact hh
  have hB:1≤B:=by
    have he:Real.log (4:ℝ)=2*Real.log 2:=by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
    have hh:=Real.log_le_log (by norm_num:0<(4:ℝ)) (show 4≤2*r+2 by linarith)
    rw [he] at hh
    linarith
  have hA:0≤A:=Real.log_nonneg (by apply (le_div_iff₀ hLp).2; simpa using hP)
  have hAr:A≤2*B:=by
    have hratio:P/L≤(2*r+2)^2:=by
      apply (div_le_iff₀ hLp).2
      have hh:4*r≤(2*r+2)^2:=by nlinarith
      nlinarith [mul_nonneg (sq_nonneg (2*r+2)) (sub_nonneg.mpr hL)]
    have hh:=Real.log_le_log (div_pos hPp hLp) hratio
    rw [Real.log_pow] at hh
    norm_num at hh
    exact hh
  have h3:Real.log (3*r)≤2*B:=by
    have hh:=Real.log_le_log (by positivity:0<3*r) (show 3*r≤(2*r+2)^2 by nlinarith)
    rw [Real.log_pow] at hh
    norm_num at hh
    exact hh
  have hlu: -8-Real.log (3*r)≤Real.log u:=by
    have hh:=Real.log_le_log (div_pos (Real.exp_pos (-8)) (by positivity:0<3*r)) hu
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity),Real.log_exp] at hh
    exact hh
  have hnu:0≤-Real.log u:=neg_nonneg.mpr (Real.log_nonpos hup.le hu1)
  have hnu2:-Real.log u≤10*B:=by linarith
  have hAB:A+6≤8*B:=by linarith
  have hm:=mul_le_mul hAB hnu2 hnu (show 0≤8*B by linarith)
  change -(160:ℝ)*B^2≤2*(A+6)*Real.log u
  nlinarith

theorem smallAngle_selection_from_lower (y:Reused.Fk (Fin d)) (hy:IsEvenFock y) (hn:‖y‖=1)
    (r q L θ:ℝ) (hr:1≤r) (hL:1≤L) (hP:L≤q*Real.sin θ^2) (hP2:q*Real.sin θ^2≤4*r)
    (hθ:0<θ) (hθπ:θ≤Real.pi/4) (hU:Real.exp (-8)/(3*r)≤majoranaRotationReturn y θ) :
    ∃ φ:ℝ,0≤φ ∧ φ≤Real.pi/2 ∧
      Real.exp (-160*Real.log (2*r+2)^2)≤majoranaRotationReturn y φ ∧
      Real.exp (-4)*L≤q*Real.sin φ^2 ∧ q*Real.sin φ^2≤2*L := by
  obtain ⟨φ,hφ,hφπ,hrφ,hwin₁,hwin₂⟩:=smallAngle_selection_explicit y hy hn q L θ (by linarith) hP hθ hθπ
  have h:=smallAngle_log_bound r (q*Real.sin θ^2) L (majoranaRotationReturn y θ) hr hL hP hP2 hU (majoranaRotationReturn_le_one y hn θ)
  exact ⟨φ,hφ,hφπ,(Real.exp_le_exp.mpr h).trans hrφ,hwin₁,hwin₂⟩

theorem smallAngle_start_theta (v:ℝ) (hv:0<v) (hv1:v≤1/2) :
    let θ:=Real.arcsin (Real.sqrt v)
    0<θ ∧ θ≤Real.pi/4 ∧ Real.sin θ^2=v := by
  have hroot:0<Real.sqrt v:=Real.sqrt_pos.mpr hv
  have hroot1:Real.sqrt v≤1:=by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hhalf:Real.sqrt v≤Real.sin (Real.pi/4):=by
    rw [Real.sin_pi_div_four]
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hv.le,div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
    exact hv1
  have hh:=Real.arcsin_le_arcsin hhalf
  rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at hh
  exact ⟨Real.arcsin_pos.mpr hroot,hh,by rw [Real.sin_arcsin (by linarith) hroot1,Real.sq_sqrt hv.le]⟩

theorem smallAngle_maximizing_triple {r s t:ℕ} (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s))
    (z:HilbertForm (2*(r+s+t)) (2*t)) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=
      (maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):ℂ))
    (L:ℝ) (hL:1≤L) (hLr:L≤(2*(r:ℝ))/4) :
    ∃ φ:ℝ,0≤φ ∧ φ≤Real.pi/2 ∧
      Real.exp (-160*Real.log (2*(r:ℝ)+2)^2)≤startingReturn (WithLp.ofLp y) (Real.sin φ^2) ∧
      Real.exp (-4)*L≤2*(s:ℝ)*Real.sin φ^2 ∧ 2*(s:ℝ)*Real.sin φ^2≤2*L := by
  let ν:=startNu (2*r) (2*s) (2*t)
  let v:=min ν (1-ν)
  let θ:=Real.arcsin (Real.sqrt v)
  have hstart:=starting_angle_bound hr hrs hst x y z hx hy hz he
  change Real.exp (-8)/(3*(r:ℝ))≤startingReturn (WithLp.ofLp y) v ∧
    2*(r:ℝ)/4≤2*(s:ℝ)*v ∧ 2*(s:ℝ)*v≤2*(2*(r:ℝ)) at hstart
  have hv:0<v:=by
    have hsp:0<(s:ℝ):=by exact_mod_cast hr.trans_le hrs
    have hrp:0<(r:ℝ):=by exact_mod_cast hr
    exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity:0<2*(r:ℝ)/4) hstart.2.1) (by positivity:0≤2*(s:ℝ))
  have hv1:v≤1/2:=by
    unfold v
    by_cases h:ν≤1/2
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  obtain ⟨hθ,hθπ,hsin⟩:=smallAngle_start_theta v hv hv1
  let Y:=gradeEmbed (WithLp.ofLp y)
  have hY:IsEvenFock Y:=gradeEmbed_even _ (by exact even_two_mul s)
  have hYn:‖Y‖=1:=by
    have hh:‖Y‖^2=1:=by rw [show Y=gradeEmbed (WithLp.ofLp y) from rfl,gradeEmbed_norm,← hilbertForm_normSq,hy,one_pow]
    nlinarith [norm_nonneg Y]
  have hU:Real.exp (-8)/(3*(r:ℝ))≤majoranaRotationReturn Y θ:=by
    rw [show Y=gradeEmbed (WithLp.ofLp y) from rfl,majoranaReturn_gradeEmbed _ _ hθ.le (by linarith [Real.pi_pos]),hsin]
    exact hstart.1
  obtain ⟨φ,hφ,hφπ,hu,hl,hh⟩:=smallAngle_selection_from_lower Y hY hYn (r:ℝ) (2*(s:ℝ)) L θ
    (by exact_mod_cast hr) hL (by rw [hsin]; exact hLr.trans hstart.2.1) (by rw [hsin]; linarith [hstart.2.2]) hθ hθπ hU
  rw [show Y=gradeEmbed (WithLp.ofLp y) from rfl,majoranaReturn_gradeEmbed _ _ hφ hφπ] at hu
  exact ⟨φ,hφ,hφπ,hu,hl,hh⟩

theorem smallAngle_L_range (p L:ℝ) (hp:8≤p)
    (hL:Real.log (p+2)^3≤L) (hU:L≤p^((1:ℝ)/3)) :
    1≤L ∧ L≤p/4 := by
  have hp0:0<p:=by linarith
  have hlog2:1/2≤Real.log 2:=by
    have hh:=Real.one_sub_inv_le_log_of_pos (by norm_num:0<(2:ℝ))
    norm_num at hh ⊢
    exact hh
  have hlog4:Real.log (4:ℝ)=2*Real.log 2:=by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  have hl:1≤Real.log (p+2):=by
    have hh:=Real.log_le_log (by norm_num:0<(4:ℝ)) (show 4≤p+2 by linarith)
    rw [hlog4] at hh
    linarith
  have hl3:1≤Real.log (p+2)^3:=by exact one_le_pow₀ hl
  let v:=p^((1:ℝ)/3)
  have hv:0<v:=Real.rpow_pos_of_pos hp0 _
  have hv3:v^3=p:=by
    unfold v
    rw [← Real.rpow_natCast,← Real.rpow_mul hp0.le]
    norm_num
  have hv2:2≤v:=by
    have hh: (2:ℝ)^3≤v^3:=by rw [hv3]; norm_num; exact hp
    exact le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) hv.le hh
  have hh:4*v≤p:=by
    rw [← hv3]
    nlinarith [mul_nonneg hv.le (show 0≤v^2-4 by nlinarith)]
  exact ⟨hl3.trans hL,hU.trans (by change v≤p/4; linarith)⟩

theorem smallAngle_maximizing_triple_range {r s t:ℕ} (hr:4≤r) (hrs:r≤s) (hst:s≤t)
    (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s))
    (z:HilbertForm (2*(r+s+t)) (2*t)) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=
      (maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):ℂ))
    (L:ℝ) (hL:Real.log (2*(r:ℝ)+2)^3≤L) (hLr:L≤(2*(r:ℝ))^((1:ℝ)/3)) :
    ∃ φ:ℝ,0≤φ ∧ φ≤Real.pi/2 ∧
      Real.exp (-160*Real.log (2*(r:ℝ)+2)^2)≤startingReturn (WithLp.ofLp y) (Real.sin φ^2) ∧
      Real.exp (-4)*L≤2*(s:ℝ)*Real.sin φ^2 ∧ 2*(s:ℝ)*Real.sin φ^2≤2*L := by
  have hr':(4:ℝ)≤r:=by exact_mod_cast hr
  obtain ⟨h₁,h₂⟩:=smallAngle_L_range (2*(r:ℝ)) L (by linarith) hL hLr
  exact smallAngle_maximizing_triple (by omega) hrs hst x y z hx hy hz he L h₁ h₂

end YangEvenCuts
