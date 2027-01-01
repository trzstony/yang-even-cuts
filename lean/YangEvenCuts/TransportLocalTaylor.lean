import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
namespace YangEvenCuts
open Set
set_option maxHeartbeats 400000

theorem transport_log_linear_error (x:ℝ) (hx:|x|≤1/2):
    |Real.log (1+x)-x|≤2*|x|^2:=by
  let g:=fun y:ℝ=>Real.log (1+y)-y
  have hd (y:ℝ) (hy:y∈Icc (-|x|) |x|):HasDerivAt g (-y/(1+y)) y:=by
    have hp:0<1+y:=by linarith [hy.1]
    have h:=((Real.hasDerivAt_log hp.ne').comp y ((hasDerivAt_id y).const_add 1)).sub (hasDerivAt_id y)
    convert h using 1
    · rfl
    · try simp only [one_mul]
      field_simp
      <;> ring
  have hb (y:ℝ) (hy:y∈Icc (-|x|) |x|):‖deriv g y‖≤2*|x|:=by
    have hp:0<1+y:=by linarith [hy.1]
    rw [(hd y hy).deriv,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos hp]
    apply (div_le_iff₀ hp).2
    have hya:|y|≤|x|:=abs_le.mpr hy
    have hh:1≤2*(1+y):=by linarith [hy.1]
    have hh':|x|≤|x| *(2*(1+y)):=by nlinarith [mul_le_mul_of_nonneg_left hh (abs_nonneg x)]
    exact hya.trans (hh'.trans_eq (by ring))
  have h0:(0:ℝ)∈Icc (-|x|) |x|:=⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
  have hx':x∈Icc (-|x|) |x|:=⟨neg_abs_le _,le_abs_self _⟩
  have hm:‖g x-g 0‖≤(2*|x|)*‖x-0‖:=(convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun y hy=>(hd y hy).differentiableAt) hb h0 hx'
  simpa [g,Real.norm_eq_abs,pow_two,mul_assoc] using hm

theorem transport_entropy_cubic_error (x:ℝ) (hx:|x|≤1/2):
    |(1+x)*Real.log (1+x)-x-x^2/2|≤2*|x|^3:=by
  let f:=fun y:ℝ=>(1+y)*Real.log (1+y)-y-y^2/2
  have hd (y:ℝ) (hy:y∈Icc (-|x|) |x|):HasDerivAt f (Real.log (1+y)-y) y:=by
    have hp:0<1+y:=by linarith [hy.1]
    have h₀:HasDerivAt (fun y:ℝ=>1+y) 1 y:=(hasDerivAt_id y).const_add 1
    have hlog:HasDerivAt (fun y:ℝ=>Real.log (1+y)) (1+y)⁻¹ y:=by
      simpa only [Function.comp_def,mul_one] using (Real.hasDerivAt_log hp.ne').comp y h₀
    have h:=((h₀.mul hlog).sub (hasDerivAt_id y)).sub (((hasDerivAt_id y).pow 2).div_const 2)
    convert h using 1
    · funext u
      rfl
    · simp only [id,one_mul,pow_one,Nat.cast_ofNat]
      field_simp
      <;> ring
  have hb (y:ℝ) (hy:y∈Icc (-|x|) |x|):‖deriv f y‖≤2*|x|^2:=by
    rw [(hd y hy).deriv,Real.norm_eq_abs]
    have hya:|y|≤|x|:=abs_le.mpr hy
    exact (transport_log_linear_error _ (hya.trans hx)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hya 2) (by norm_num))
  have h0:(0:ℝ)∈Icc (-|x|) |x|:=⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
  have hx':x∈Icc (-|x|) |x|:=⟨neg_abs_le _,le_abs_self _⟩
  have hm:‖f x-f 0‖≤(2*|x|^2)*‖x-0‖:=(convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun y hy=>(hd y hy).differentiableAt) hb h0 hx'
  have he:2*|x|^2*|x|=2*|x|^3:=by ring
  have hzero:f 0=0:=by unfold f; norm_num
  rw [hzero,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,he] at hm
  exact hm

theorem transport_log_small (x:ℝ) (hx:|x|≤1/2):
    |Real.log (1+x)|≤2*|x|:=by
  have h₁:=transport_log_linear_error x hx
  have h₂:2*|x|^2≤|x|:=by nlinarith [mul_le_mul_of_nonneg_left hx (abs_nonneg x)]
  calc
    _=|Real.log (1+x)-x+x|:=by ring_nf
    _≤|Real.log (1+x)-x|+|x|:=abs_add_le _ _
    _≤_:=by linarith
end YangEvenCuts
