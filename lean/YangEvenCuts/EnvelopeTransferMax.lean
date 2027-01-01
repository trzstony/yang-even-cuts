import YangEvenCuts.EnvelopeTransferDiscrete

namespace YangEvenCuts

theorem weightedEnvelope_swap12 (A B C:ℝ) : weightedEnvelope A B C=weightedEnvelope B A C := by
  unfold weightedEnvelope
  rw [logEnvelope_swap12]

theorem weightedEnvelope_swap23 (A B C:ℝ) : weightedEnvelope A B C=weightedEnvelope A C B := by
  unfold weightedEnvelope
  rw [logEnvelope_swap23]

/-- This implication is used only after the weighted multiplication theorem
establishes the envelope upper bound on every homogeneous triple. -/
theorem slotTransferMax_le_envelope (r s t:ℕ) (hr:0<r) (hs:0<s)
    (hUpper:∀ a b c:ℕ, maximalVolumeSq (2*(a+b+c)) (2*a) (2*b) (2*c)≤weightedEnvelope a b c) :
    slotTransferMax (2*(r+s+t)) (2*r) (2*s) (2*t) (particleR (r+s+t) r) (particleR (r+s+t) s)≤
      weightedEnvelope r s t/maximalVolumeSq (2*(r+s+t)) (2*r) (2*s) (2*t) := by
  have hF : 0<maximalVolumeSq (2*(r+s+t)) (2*r) (2*s) (2*t) := by
    unfold maximalVolumeSq
    exact pow_pos (maxVolume_pos r s t) _
  have hp : 0≤particleR (r+s+t) r/particleR (r+s+t) s :=
    (div_pos (particleR_pos hr (by omega)) (particleR_pos hs (by omega))).le
  unfold slotTransferMax
  apply Finset.sup'_le
  intro h hh
  have hhs : h≤s := by
    have := Finset.mem_range.mp hh
    omega
  unfold transferRatio
  apply div_le_div_of_nonneg_right _ hF.le
  have hU := hUpper (r+h) (s-h) t
  rw [show r+h+(s-h)+t=r+s+t by omega,
      show 2*(r+h)=2*h+2*r by omega,
      show 2*(s-h)=2*s-2*h by omega] at hU
  exact (mul_le_mul_of_nonneg_left hU (pow_nonneg hp _)).trans (discreteEnvelope_transfer r s t h hr hs hhs)

theorem transferConstant_le_envelope (r s t:ℕ) (hr:0<r) (hs:0<s) (ht:0<t)
    (hUpper:∀ a b c:ℕ, maximalVolumeSq (2*(a+b+c)) (2*a) (2*b) (2*c)≤weightedEnvelope a b c) :
    transferConstant (2*(r+s+t)) (2*r) (2*s) (2*t)
      (particleR (r+s+t) r) (particleR (r+s+t) s) (particleR (r+s+t) t)≤
      weightedEnvelope r s t/maximalVolumeSq (2*(r+s+t)) (2*r) (2*s) (2*t) := by
  let d := 2*(r+s+t)
  have h12 := slotTransferMax_le_envelope r s t hr hs hUpper
  have h21 := slotTransferMax_le_envelope s r t hs hr hUpper
  have h13 := slotTransferMax_le_envelope r t s hr ht hUpper
  have h31 := slotTransferMax_le_envelope t r s ht hr hUpper
  have h23 := slotTransferMax_le_envelope s t r hs ht hUpper
  have h32 := slotTransferMax_le_envelope t s r ht hs hUpper
  rw [show s+r+t=r+s+t by omega] at h21
  rw [show r+t+s=r+s+t by omega] at h13
  rw [show t+r+s=r+s+t by omega] at h31
  rw [show s+t+r=r+s+t by omega] at h23
  rw [show t+s+r=r+s+t by omega] at h32
  have e12 : maximalVolumeSq d (2*r) (2*s) (2*t)=maximalVolumeSq d (2*s) (2*r) (2*t) := by
    unfold maximalVolumeSq
    rw [maxVolume_swap12 (by omega) (by omega) (by omega) (even_two_mul _) (even_two_mul _)]
  have e13 : maximalVolumeSq d (2*r) (2*s) (2*t)=maximalVolumeSq d (2*r) (2*t) (2*s) := by
    unfold maximalVolumeSq
    rw [maxVolume_swap23 (by omega) (by omega) (by omega) (even_two_mul _) (even_two_mul _)]
  have e31 : maximalVolumeSq d (2*r) (2*s) (2*t)=maximalVolumeSq d (2*t) (2*r) (2*s) := by
    rw [e13]
    unfold maximalVolumeSq
    rw [maxVolume_swap12 (by omega) (by omega) (by omega) (even_two_mul _) (even_two_mul _)]
  have e23 : maximalVolumeSq d (2*r) (2*s) (2*t)=maximalVolumeSq d (2*s) (2*t) (2*r) := by
    rw [e12]
    unfold maximalVolumeSq
    rw [maxVolume_swap23 (by omega) (by omega) (by omega) (even_two_mul _) (even_two_mul _)]
  have e32 : maximalVolumeSq d (2*r) (2*s) (2*t)=maximalVolumeSq d (2*t) (2*s) (2*r) := by
    rw [e23]
    unfold maximalVolumeSq
    rw [maxVolume_swap12 (by omega) (by omega) (by omega) (even_two_mul _) (even_two_mul _)]
  change slotTransferMax d (2*s) (2*r) (2*t) _ _≤_ at h21
  change slotTransferMax d (2*r) (2*t) (2*s) _ _≤_ at h13
  change slotTransferMax d (2*t) (2*r) (2*s) _ _≤_ at h31
  change slotTransferMax d (2*s) (2*t) (2*r) _ _≤_ at h23
  change slotTransferMax d (2*t) (2*s) (2*r) _ _≤_ at h32
  rw [← e12,weightedEnvelope_swap12 s r t] at h21
  rw [← e13,weightedEnvelope_swap23 r t s] at h13
  rw [← e31,weightedEnvelope_swap12 t r s,weightedEnvelope_swap23 r t s] at h31
  rw [← e23,weightedEnvelope_swap23 s t r,weightedEnvelope_swap12 s r t] at h23
  rw [← e32,weightedEnvelope_swap12 t s r,weightedEnvelope_swap23 s t r,weightedEnvelope_swap12 s r t] at h32
  unfold transferConstant
  exact max_le (max_le h12 h21) (max_le (max_le h13 h31) (max_le h23 h32))

end YangEvenCuts
