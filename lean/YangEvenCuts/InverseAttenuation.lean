import YangEvenCuts.InverseContraction
import YangEvenCuts.InverseDeficitNumeric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {d:ℕ}

noncomputable def inverseAngle (h:ℝ):ℝ:=Real.arctan (Real.sqrt h)
noncomputable def inverseAttenuate (z h:ℝ) (f:Reused.Fk (Fin d)):Reused.Fk (Fin d):=
  inverseDamp (z-(1/2)*Real.log (1+h)) f

theorem inverseAngle_cos (h:ℝ) (hh:0  ≤  h):Real.cos (inverseAngle h)=1/Real.sqrt (1+h):=by
  rw [inverseAngle,Real.cos_arctan,Real.sq_sqrt hh]

theorem inverseAngle_sin (h:ℝ) (hh:0  ≤  h):Real.sin (inverseAngle h)=Real.sqrt h/Real.sqrt (1+h):=by
  rw [inverseAngle,Real.sin_arctan,Real.sq_sqrt hh]

theorem inverseAttenuate_damp (z h:ℝ) (hh:0 ≤ h) (f:Reused.Fk (Fin d)):
    fockD (fun _=>Real.sqrt (Real.cos (inverseAngle h))) (inverseAttenuate z h f)=inverseDamp z f:=by
  have hh1:0<1+h:=by linarith
  have hc:Real.cos (inverseAngle h)=Real.exp (-(1/2)*Real.log (1+h)):=by
    rw [inverseAngle_cos h hh,show -(1/2:ℝ)*Real.log (1+h)=Real.log (1+h)*(-(1/2:ℝ)) by ring,←Real.rpow_def_of_pos hh1]
    rw [Real.rpow_neg hh1.le,Real.sqrt_eq_rpow,one_div]
  have hs:Real.sqrt (Real.cos (inverseAngle h))=Real.exp (-(1/4)*Real.log (1+h)):=by
    rw [hc,Real.sqrt_eq_rpow,←Real.exp_mul]
    congr 1
    ring
  ext S
  rw [fockD_apply,fockWeight_const,hs,←Complex.ofReal_pow,←Real.exp_nat_mul,inverseAttenuate,inverseDamp_apply,inverseDamp_apply]
  rw [←mul_assoc,←Complex.ofReal_mul,←Real.exp_add]
  congr 3
  ring

theorem inverseAttenuate_contract (z h:ℝ) (hh:0 ≤ h) (hhz:h ≤ z) (f:Reused.Fk (Fin d)):
    ‖inverseAttenuate z h f‖ ≤ ‖f‖:=by
  apply inverseDamp_contract
  linarith [Real.log_le_sub_one_of_pos (show 0<1+h by linarith)]

theorem inverseAttenuate_gain (z h:ℝ) (hh:0 ≤ h) (hh1:h ≤ 1/2) (f:Reused.Fk (Fin d)):
    ‖inverseDamp z f‖^2+(3/8)*h*inverseDegreeMean (inverseDamp z f) ≤ ‖inverseAttenuate z h f‖^2:=by
  have hl:3*h/4 ≤ Real.log (1+h):=by
    have he:=Real.le_log_one_add_of_nonneg hh
    have he':3*h/4 ≤ 2*h/(h+2):=by apply (le_div_iff₀ (by linarith : 0<h+2)).2; nlinarith only [mul_nonneg hh (show 0 ≤ 1/2-h by linarith),hh]
    linarith
  rw [inverseDamp_norm_sq,inverseDamp_degree_mean,inverseAttenuate,inverseDamp_norm_sq,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro S hS
  have he:1+(3/8)*h*(S.card:ℝ) ≤ Real.exp ((1/2)*Real.log (1+h)*(S.card:ℝ)):=by
    have hmul:=mul_le_mul_of_nonneg_right hl (show 0 ≤ (S.card:ℝ) by positivity)
    linarith [Real.add_one_le_exp ((1/2)*Real.log (1+h)*(S.card:ℝ))]
  rw [show -(z-(1/2)*Real.log (1+h))*(S.card:ℝ)= -z*(S.card:ℝ)+(1/2)*Real.log (1+h)*(S.card:ℝ) by ring,Real.exp_add]
  nlinarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ Real.exp (-z*(S.card:ℝ))*‖f S‖^2 by positivity)]

theorem inverseAttenuate_parity (z h:ℝ) (f:Reused.Fk (Fin d)) (p:ℕ) (hf:InverseFixedParity p f):
    InverseFixedParity p (inverseAttenuate z h f):=by
  intro S hS
  rw [inverseAttenuate,inverseDamp_apply,hf S hS,mul_zero]

theorem inverseAttenuate_return (z h:ℝ) (hh:0<h) (f:Reused.Fk (Fin d)) (p:ℕ) (hf:InverseFixedParity p f):
    majoranaRotationReturn (inverseAttenuate z h f) (inverseAngle h)=
      ∑ j∈Finset.range (d+1),h^j*‖inverseM j (inverseDamp z f)‖^2:=by
  have hp:0 < inverseAngle h:=Real.arctan_pos.mpr (Real.sqrt_pos.2 hh)
  have hπ:inverseAngle h<Real.pi/2:=Real.arctan_lt_pi_div_two _
  have hs:0<Real.sin (inverseAngle h):=Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])
  have hc:0<Real.cos (inverseAngle h):=Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hπ⟩
  rw [majoranaRotationReturn_physical _ _ hp hπ.le]
  have H:=inverse_return_M_expansion (Real.cos (inverseAngle h)/Real.sin (inverseAngle h)) (div_pos hc hs) _ p (inverseAttenuate_parity z h f p hf)
  dsimp only at H
  rw [(rotation_angle_parameters _ hp hπ.le).1,(rotation_angle_parameters _ hp hπ.le).2,inverseAttenuate_damp z h hh.le] at H
  have he:(Real.sin (inverseAngle h)/Real.cos (inverseAngle h))^2=h:=by
    rw [inverseAngle_cos h hh.le,inverseAngle_sin h hh.le]
    have hn:Real.sqrt (1+h)≠0:=(Real.sqrt_pos.2 (by linarith)).ne'
    rw [div_div_div_cancel_right₀ hn,div_one,Real.sq_sqrt hh.le]
  rwa [he] at H

end YangEvenCuts
