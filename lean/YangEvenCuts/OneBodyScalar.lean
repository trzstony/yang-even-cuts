import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace YangEvenCuts

theorem oneBody_w_bound (γ z:ℝ) (hγ0:0<γ) (hγ1:γ≤1) (hz0:0≤z) (hzγ:z≤γ) :
    1-2*γ*z+γ^2≤2*(1-z) := by
  have h := mul_nonneg (sub_nonneg.mpr hγ1) (show 0≤1+γ-2*z by linarith)
  nlinarith only [h]

theorem oneBody_second_bound (γ z:ℝ) (hγ0:0<γ) (hγ1:γ≤1) (hz0:0≤z) (hzγ:z≤γ) (hz1 : z < 1) :
    let w := 1-2*γ*z+γ^2;
    -8*w*z/(γ*(1-z^2))+4*w^2*(1+z^2)/(γ^2*(1-z^2)^2)≤32/γ^2 := by
  let w := 1-2*γ*z+γ^2
  have hw : 0≤w := by
    change 0≤1-2*γ*z+γ^2
    nlinarith [sq_nonneg (γ-z),mul_nonneg (show 0≤1-z by linarith) (show 0≤1+z by linarith)]
  have h1z : 0<1-z := by linarith
  have hp : 0<1-z^2 := by nlinarith [mul_pos (show 0<1+z by linarith) h1z]
  have hγ2 : 0<γ^2 := sq_pos_of_pos hγ0
  have hw2 : w^2≤4*(1-z)^2 := by
    have hh := pow_le_pow_left₀ hw (oneBody_w_bound γ z hγ0 hγ1 hz0 hzγ) 2
    nlinarith only [hh]
  have hz2 : 1+z^2≤2*(1+z)^2 := by nlinarith [sq_nonneg z]
  have hM := mul_le_mul hw2 hz2 (by positivity : 0≤1+z^2) (by positivity : 0≤4*(1-z)^2)
  have hM' : 4*w^2*(1+z^2)≤32*(1-z^2)^2 := by
    nlinarith only [hM]
  have hfrac : 4*w^2*(1+z^2)/(γ^2*(1-z^2)^2)≤32/γ^2 := by
    rw [div_mul_eq_div_div]
    have h0 : 4*w^2*(1+z^2)/(1-z^2)^2≤32 :=
      (div_le_iff₀ (sq_pos_of_pos hp)).mpr hM'
    calc
      _ = (4*w^2*(1+z^2)/(1-z^2)^2)/γ^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h0 hγ2.le
  have hneg : -8*w*z/(γ*(1-z^2))≤0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_nonneg hw hz0]) (by positivity)
  change -8*w*z/(γ*(1-z^2))+4*w^2*(1+z^2)/(γ^2*(1-z^2)^2)≤32/γ^2
  linarith

noncomputable def oneBodyW (w₀ θ:ℝ) : ℝ := w₀*Real.exp (4*θ)
noncomputable def oneBodyZ (γ w₀ θ:ℝ) := (1+γ^2-oneBodyW w₀ θ)/(2*γ)
noncomputable def oneBodyL (γ w₀ θ:ℝ) := (1/2:ℝ)*Real.log (oneBodyW w₀ θ/(1-(oneBodyZ γ w₀ θ)^2))

theorem oneBodyW_deriv (w₀ θ:ℝ) : HasDerivAt (oneBodyW w₀) (4*oneBodyW w₀ θ) θ := by
  unfold oneBodyW
  have h := ((Real.hasDerivAt_exp (4*θ)).comp θ ((hasDerivAt_id θ).const_mul 4)).const_mul w₀
  have he : 4*(w₀*Real.exp (4*θ))=w₀*(Real.exp (4*θ)*(4*1)) := by ring
  rw [he]
  exact h

theorem oneBodyZ_deriv (γ w₀ θ:ℝ) :
    HasDerivAt (oneBodyZ γ w₀) (-2*oneBodyW w₀ θ/γ) θ := by
  unfold oneBodyZ
  have h := ((oneBodyW_deriv w₀ θ).const_sub (1+γ^2)).div_const (2*γ)
  convert h using 1
  ring

theorem oneBodyL_deriv (γ w₀ θ:ℝ) (hγ:γ≠0) (hw₀:0<w₀)
    (hz:|oneBodyZ γ w₀ θ|<1) :
    HasDerivAt (oneBodyL γ w₀)
      (2-2*oneBodyW w₀ θ*oneBodyZ γ w₀ θ/(γ*(1-(oneBodyZ γ w₀ θ)^2))) θ := by
  have hw : 0<oneBodyW w₀ θ := mul_pos hw₀ (Real.exp_pos _)
  have hzp : 0<1-(oneBodyZ γ w₀ θ)^2 := by
    have hh := abs_lt.mp hz
    nlinarith [mul_pos (show 0<1+oneBodyZ γ w₀ θ by linarith) (show 0<1-oneBodyZ γ w₀ θ by linarith)]
  have hp := ((oneBodyZ_deriv γ w₀ θ).pow 2).const_sub 1
  have h := (((oneBodyW_deriv w₀ θ).log hw.ne').sub (hp.log hzp.ne')).const_mul (1/2)
  have hEq : oneBodyL γ w₀ =ᶠ[nhds θ]
      fun t => (1/2:ℝ)*(Real.log (oneBodyW w₀ t)-Real.log (1-(oneBodyZ γ w₀ t)^2)) := by
    have he₁ := (oneBodyW_deriv w₀ θ).continuousAt.eventually_ne hw.ne'
    have he₂ := hp.continuousAt.eventually_ne hzp.ne'
    filter_upwards [he₁,he₂] with t h1 h2
    unfold oneBodyL
    change 1-oneBodyZ γ w₀ t^2≠0 at h2
    rw [Real.log_div h1 h2]
  have hh := h.congr_of_eventuallyEq hEq
  convert hh using 1
  change 2-2*oneBodyW w₀ θ*oneBodyZ γ w₀ θ/(γ*(1-(oneBodyZ γ w₀ θ)^2)) =
    (1/2:ℝ)*(4*oneBodyW w₀ θ/oneBodyW w₀ θ -
      (-(2*oneBodyZ γ w₀ θ^1*(-2*oneBodyW w₀ θ/γ)))/(1-(oneBodyZ γ w₀ θ)^2))
  field_simp [hγ,hw.ne',hzp.ne']
  ring

end YangEvenCuts
