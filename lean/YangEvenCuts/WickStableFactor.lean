import YangEvenCuts.WickStableNumeric

namespace YangEvenCuts

theorem wickStableFactor {q J a:ℕ} (hq:2≤q) (hJ:1≤J) (ha:a≤2*J)
    {α:ℝ} (hα:0≤α) (hα':α≤1) :
    3*(q:ℝ)^(6*a)*Real.exp (2*α*(2*(a+1:ℝ)*Real.sqrt 2))≤wickStableK q J := by
  have hq0:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
  have hq2:2≤(q:ℝ):=by exact_mod_cast hq
  have hlog:1/2≤Real.log (q:ℝ):=by
    have h:=Real.log_le_log (by norm_num : (0:ℝ)<2) hq2
    have hg := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at hg
    linarith
  have hJr:1≤(J:ℝ):=by exact_mod_cast hJ
  have har:(a:ℝ)≤2*(J:ℝ):=by exact_mod_cast ha
  have hs:Real.sqrt 2≤(2:ℝ):=by
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg 2]
  have he:2*α*(2*(a+1:ℝ)*Real.sqrt 2)≤24*(J:ℝ):=by
    calc
      _ ≤ 2*1*(2*(a+1:ℝ)*2) := by gcongr
      _ ≤ _ := by linarith
  have h3:3≤Real.exp 2:=by linarith [Real.add_one_le_exp (2:ℝ)]
  have hlogq:0≤Real.log (q:ℝ):=by linarith
  have hremain:2+((6*a:ℕ):ℝ)*Real.log q+2*α*(2*(a+1:ℝ)*Real.sqrt 2)≤100*(J:ℝ)*Real.log q:=by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right har hlogq,
      mul_le_mul_of_nonneg_left hlog (show 0≤(J:ℝ) by positivity)]
  calc
    _ ≤ Real.exp 2*(q:ℝ)^(6*a)*Real.exp (2*α*(2*(a+1:ℝ)*Real.sqrt 2)):=by gcongr
    _ = Real.exp (2+((6*a:ℕ):ℝ)*Real.log q+2*α*(2*(a+1:ℝ)*Real.sqrt 2)):=by
      rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_log hq0]
    _ ≤ _ := Real.exp_le_exp.mpr hremain

end YangEvenCuts
