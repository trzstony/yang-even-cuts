import YangEvenCuts.PrimitiveRatioBounds

namespace YangEvenCuts
open scoped BigOperators
section
variable {d q:ℕ}

noncomputable def primitiveE (f:Form d q) (i:ℕ) : ℝ :=
    ‖primitiveProjection d i (primitiveGramPower f i)‖^2/((q.choose i:ℝ)*(1-particleFraction d q)^i)

noncomputable def normalizedSectorPurity (f:Form d q) (j:ℕ) : ℝ :=
    contractionSectorPurity f j/(q.choose j:ℝ)

theorem primitiveE_nonneg (f:Form d q) (i:ℕ) (hd:2*q≤d) (hq:0<q) :
    0≤primitiveE f i := by
  unfold primitiveE
  apply div_nonneg (sq_nonneg _)
  exact mul_nonneg (by positivity) (pow_nonneg (by linarith [particleFraction_le_half d q hq hd]) _)

theorem normalizedSectorPurity_expansion (f:Form d q) (hd:2*q≤d) (hq:0<q) (j:ℕ) (hj:j≤q) :
    normalizedSectorPurity f j=
      ∑ i∈Finset.range (j+1),(j.choose i:ℝ)*(1-particleFraction d q)^i*primitiveRatio d q i j*primitiveE f i := by
  unfold normalizedSectorPurity
  rw [primitiveGram_purity_expansion f hd j hj,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hi':i≤j:=by have :=Finset.mem_range.mp hi; omega
  have hden:0<((d-2*i).choose (j-i):ℝ):=by exact_mod_cast Nat.choose_pos (show j-i≤d-2*i by omega)
  have hqi:0<(q.choose i:ℝ):=by exact_mod_cast Nat.choose_pos (hi'.trans hj)
  have hqj:0<(q.choose j:ℝ):=by exact_mod_cast Nat.choose_pos hj
  have hb:0<1-particleFraction d q:=by linarith [particleFraction_le_half d q hq hd]
  have hc:(q.choose j:ℝ)*(j.choose i:ℝ)=(q.choose i:ℝ)*((q-i).choose (j-i):ℝ):=by exact_mod_cast Nat.choose_mul (n:=q) hi'
  unfold primitiveRatio primitiveE
  field_simp [hden.ne',hqi.ne',hqj.ne',hb.ne']
  rw [mul_assoc (((q-i).choose (j-i):ℝ)*‖primitiveProjection d i (primitiveGramPower f i)‖^2),hc]
  ring

theorem normalizedSectorPurity_upper (f:Form d q) (hd:2*q≤d) (hq:0<q) (j:ℕ) (hj:j≤q) :
    normalizedSectorPurity f j≤
      ∑ i∈Finset.range (j+1),(j.choose i:ℝ)*(1-particleFraction d q)^i*particleFraction d q^(j-i)*primitiveE f i := by
  rw [normalizedSectorPurity_expansion f hd hq j hj]
  apply Finset.sum_le_sum
  intro i hi
  have hi':i≤j:=by have :=Finset.mem_range.mp hi; omega
  have h:=primitiveRatio_upper d q i j hq hd hi' hj
  apply mul_le_mul_of_nonneg_right _ (primitiveE_nonneg f i hd hq)
  apply mul_le_mul_of_nonneg_left h
  exact mul_nonneg (by positivity) (pow_nonneg (by linarith [particleFraction_le_half d q hq hd]) _)

theorem startingReturn_binomial (f:Form d q) (u:ℝ) :
    startingReturn f u=
      ∑ j∈Finset.range (q+1),(q.choose j:ℝ)*u^j*(1-u)^(q-j)*normalizedSectorPurity f j := by
  rw [startingReturn_symm]
  unfold startingReturn normalizedSectorPurity
  apply Finset.sum_congr rfl
  intro j hj
  rw [show 1-(1-u)=u by ring]
  have hp:0<(q.choose j:ℝ):=by exact_mod_cast Nat.choose_pos (by have :=Finset.mem_range.mp hj; omega)
  field_simp [hp.ne']

end
end YangEvenCuts
