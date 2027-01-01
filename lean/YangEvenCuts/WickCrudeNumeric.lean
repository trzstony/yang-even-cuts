import YangEvenCuts.WickNormalBound
import YangEvenCuts.WickOmegaPowers

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem nat_succ_le_two_pow (a:ℕ) : a+1≤2^a := by
  induction a with
  | zero=>simp
  | succ a ih => rw [pow_succ]; omega

theorem wickFock_normal_uniform {a e q:ℕ} (hq:2≤q) (ha:a≤q) (he:e≤a)
    (v:Form (d+d) e) (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeLE (2*q) ξ) :
    ‖wickFock 0 (gradeEmbed v) ξ‖≤(q:ℝ)^(4*a)*‖gradeEmbed v‖*‖ξ‖ := by
  have hq':(2:ℝ)≤q:=by exact_mod_cast hq
  have hc:(e+1:ℝ)≤(q:ℝ)^a:=by
    calc
      _ ≤ (a+1:ℝ):=by exact_mod_cast Nat.succ_le_succ he
      _ ≤ (2:ℝ)^a:=by exact_mod_cast nat_succ_le_two_pow a
      _ ≤ _:=pow_le_pow_left₀ (by norm_num) hq' _
  have hbase:(2*q+e:ℝ)≤(q:ℝ)^3:=by
    have hh:(e:ℝ)≤q:=by exact_mod_cast he.trans ha
    nlinarith [mul_nonneg (show (0:ℝ)≤q by positivity) (show 0≤(q:ℝ)^2-3 by nlinarith)]
  have hpow:(2*q+e:ℝ)^e≤(q:ℝ)^(3*a):=by
    calc
      _ ≤ ((q:ℝ)^3)^e:=pow_le_pow_left₀ (by positivity) hbase _
      _ = (q:ℝ)^(3*e):=by rw [pow_mul]
      _ ≤ _:=pow_le_pow_right₀ (by linarith) (by omega)
  have hh:=wickFock_normal_bound (2*q) (by omega) v ξ hξ
  push_cast at hh
  calc
    _ ≤ _:=hh
    _ ≤ ((q:ℝ)^a*(q:ℝ)^(3*a))*‖gradeEmbed v‖*‖ξ‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hc hpow (by positivity) (by positivity)) (norm_nonneg _)) (norm_nonneg _)
    _ = _:=by rw [←pow_add]; congr 3 <;> omega

theorem wickOmega_step_numeric (q a:ℕ) (hq:2≤q) (ha:a≤q) :
    Real.sqrt ((q:ℝ)*(a.choose 2:ℝ))≤(q:ℝ)^2 := by
  have hchoose:(a.choose 2:ℝ)≤(q:ℝ)^2:=by
    calc
      _ ≤ (a:ℝ)^2:=by exact_mod_cast Nat.choose_le_pow a 2
      _ ≤ _:=pow_le_pow_left₀ (by positivity) (by exact_mod_cast ha) _
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have hq':(2:ℝ)≤q:=by exact_mod_cast hq
  calc
    _ ≤ (q:ℝ)*(q:ℝ)^2:=mul_le_mul_of_nonneg_left hchoose (by positivity)
    _ ≤ ((q:ℝ)^2)^2:=by nlinarith

theorem wickOmega_pow_numeric (b:ℝ) {a q:ℕ} (hq:2≤q) (ha:a≤q)
    (hb:0≤b) (hd:b^2*(d:ℝ)≤q) (v:Form (d+d) a) (j:ℕ) (hj:2*j≤a) :
    ‖((wickOmegaScaled b d)^j) (gradeEmbed v)‖≤(q:ℝ)^a*‖gradeEmbed v‖ := by
  have hh:=wickOmegaScaled_pow_bound b q a j hb hd (gradeEmbed v) (gradeEmbed_degreeLE v)
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  calc
    _ ≤ ((q:ℝ)^2)^j:=pow_le_pow_left₀ (Real.sqrt_nonneg _) (wickOmega_step_numeric q a hq ha) _
    _ = (q:ℝ)^(2*j):=by rw [pow_mul]
    _ ≤ _:=pow_le_pow_right₀ (by exact_mod_cast (show 1≤q by omega)) hj

end
end YangEvenCuts
