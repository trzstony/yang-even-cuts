import YangEvenCuts.PairModeFalling

namespace YangEvenCuts

theorem pairMode_primitive_upper {d q j:ℕ} (f:Form d q) (hq:0<q) (hd:2*q≤d) (hj:2*j≤q)
    (tau:ℝ) (htau:0≤tau)
    (hW:‖primitiveProjection d j (primitiveGramPower f j)‖^2≤
      ((q:ℝ)*(1-particleFraction d q)*tau)^j/(j.factorial:ℝ)) :
    primitiveE f j≤tau^j*Real.exp ((j:ℝ)^2/q) := by
  have hq0:0<(q:ℝ):=by exact_mod_cast hq
  have hb:0<1-particleFraction d q:=by linarith [particleFraction_le_half d q hq hd]
  have hf:0<(j.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos j
  have hc:0<(q.choose j:ℝ):=by exact_mod_cast Nat.choose_pos (show j≤q by omega)
  have hfall:=pairMode_descFactorial_lower hq hj
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at hfall
  unfold primitiveE
  apply (div_le_iff₀ (mul_pos hc (pow_pos hb _))).mpr
  apply hW.trans
  apply (div_le_iff₀ hf).mpr
  rw [mul_pow,mul_pow]
  have hmult:=mul_le_mul_of_nonneg_right hfall (mul_nonneg (pow_nonneg hb.le j) (pow_nonneg htau j))
  calc
    _ = (q:ℝ)^j*((1-particleFraction d q)^j*tau^j):=by ring
    _ ≤ _:=hmult
    _ = _:=by ring

end YangEvenCuts
