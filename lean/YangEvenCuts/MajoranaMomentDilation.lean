import YangEvenCuts.MajoranaReturn
import YangEvenCuts.ManyFractionVolume

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

theorem majoranaMomentFock_dilation_normSq (f:Reused.Fk (Fin d)) (t:ℝ) :
    ‖fockD (fun _=>t) (majoranaMomentFock f)‖^2=majoranaMomentPoly f (t^2) := by
  rw [EuclideanSpace.norm_sq_eq,majoranaMomentPoly]
  apply Finset.sum_congr rfl
  intro S _
  rw [fockD_apply,fockWeight_const]
  change ‖(t:ℂ)^S.card*(majoranaMoment f S:ℂ)‖^2=_
  rw [norm_mul,mul_pow,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    ← pow_mul,Nat.mul_comm S.card 2,pow_mul,sq_abs,sq_abs]
  ring

theorem halfFraction_dilation_sq (h:ℝ) (hh:0<h^2/2) (hb:h^2/2<1) :
    (h*fractionV (1/2)/fractionV (h^2/2))^2=Real.sqrt ((h^2/2)/(1-h^2/2)) := by
  have hv:=fractionV_pos _ hh hb
  have hv2:=fractionV_squared_scale (h^2/2) hh hb
  have hvh:=fractionV_squared_scale (1/2) (by norm_num) (by norm_num)
  rw [show (1:ℝ)-1/2=1/2 by norm_num,fracNormScale,mul_comm,← sq,Real.sq_sqrt (by norm_num)] at hvh
  rw [div_pow,mul_pow,hvh,hv2]
  unfold fracNormScale
  have h1:0<Real.sqrt (1-h^2/2):=Real.sqrt_pos.mpr (by linarith)
  have h2:0<Real.sqrt (h^2/2):=Real.sqrt_pos.mpr hh
  rw [show 1-(1-h^2/2)=h^2/2 by ring,Real.sqrt_div hh.le]
  rw [show (1:ℝ)-1/2=1/2 by norm_num,show h^2*(1/2)=Real.sqrt (h^2/2)^2 by rw [Real.sq_sqrt hh.le]; ring]
  field_simp [h1.ne',h2.ne']

theorem halfFraction_return_angle (h:ℝ) (hh:0<h^2/2) (hb:h^2/2≤1/2) :
    Real.tan (Real.arcsin (|h|/Real.sqrt 2))=Real.sqrt ((h^2/2)/(1-h^2/2)) := by
  let t:=|h|/Real.sqrt 2
  have ht:0≤t:=by unfold t; positivity
  have hs:t^2=h^2/2:=by unfold t; rw [div_pow,sq_abs,Real.sq_sqrt (by norm_num)]
  have ht1:t≤1:=by nlinarith
  have hts:Real.sin (Real.arcsin t)=t:=Real.sin_arcsin (by linarith) ht1
  have htc:Real.cos (Real.arcsin t)=Real.sqrt (1-t^2):=Real.cos_arcsin t
  rw [Real.tan_eq_sin_div_cos,hts,htc,hs,Real.sqrt_div hh.le]
  congr 1
  rw [← hs,Real.sqrt_sq ht]

theorem halfFraction_angle_range (h:ℝ) (hb:h^2/2≤1/2) :
    0≤2*Real.arcsin (|h|/Real.sqrt 2) ∧ 2*Real.arcsin (|h|/Real.sqrt 2)≤Real.pi/2 := by
  have hs:(|h|/Real.sqrt 2)^2=h^2/2:=by rw [div_pow,sq_abs,Real.sq_sqrt (by norm_num)]
  have ht:0≤|h|/Real.sqrt 2:=by positivity
  have ht1:|h|/Real.sqrt 2≤Real.sin (Real.pi/4):=by
    rw [Real.sin_pi_div_four]
    apply le_of_sq_le_sq _ (by positivity)
    rw [hs,div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
    exact hb
  have ha:=Real.arcsin_le_arcsin ht1
  rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at ha
  exact ⟨by linarith [Real.arcsin_nonneg.mpr ht],by linarith⟩

theorem halfFraction_local_norm_return (f:Reused.Fk (Fin d)) (hf:IsEvenFock f) (h:ℝ)
    (hh:0<h^2/2) (hb:h^2/2≤1/2) :
    (fracNormScale (h^2/2))^(d+d) *
      ‖fockD (fun _=>h*fractionV (1/2)/fractionV (h^2/2)) (majoranaMomentFock f)‖^2 =
        majoranaRotationReturn f (2*Real.arcsin (|h|/Real.sqrt 2)) := by
  have ha:=halfFraction_angle_range h hb
  rw [majoranaRotationReturn_formula f hf _ ha.1 ha.2,
    show 2*Real.arcsin (|h|/Real.sqrt 2)/2=Real.arcsin (|h|/Real.sqrt 2) by ring,
    halfFraction_return_angle h hh hb,majoranaMomentFock_dilation_normSq,
    halfFraction_dilation_sq h hh (by linarith)]
  congr 1
  unfold fracNormScale
  rw [show d+d=2*d by omega,pow_mul,Real.sq_sqrt (by linarith),
    Real.sq_sqrt (show 0≤(h^2/2)/(1-h^2/2) by exact div_nonneg hh.le (by linarith))]
  congr 1
  have hd:1-h^2/2>0:=by linarith
  have hd' :2-h^2≠0:=by linarith
  have he:1+(h^2/2)/(1-h^2/2)≠0:=by positivity
  field_simp [hd.ne',hd',he]
  <;> ring

end
end YangEvenCuts
