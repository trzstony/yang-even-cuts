import YangEvenCuts.EnvelopeMaximum

namespace YangEvenCuts

theorem yang_volume_envelope (r s t:ℕ) :
    yang r s t≤maximalVolumeSq (2*(r+s+t)) (2*r) (2*s) (2*t) ∧
      maximalVolumeSq (2*(r+s+t)) (2*r) (2*s) (2*t)≤weightedEnvelope r s t :=
  ⟨maxVolume_yang_lower r s t,maximalVolumeSq_le_weightedEnvelope r s t⟩

theorem yang_volume_zero_slot (r s t:ℕ) (h:r=0∨s=0∨t=0) :
    maximalVolumeSq (2*(r+s+t)) (2*r) (2*s) (2*t)=1 := by
  have he:weightedEnvelope r s t=1:=by
    rcases h with h|h|h
    · subst r
      rw [weightedEnvelope_swap12,weightedEnvelope_swap23]
      simp only [Nat.cast_zero,weightedEnvelope_zero]
    · subst s
      rw [weightedEnvelope_swap23]
      simp only [Nat.cast_zero,weightedEnvelope_zero]
    · subst t
      simp only [Nat.cast_zero,weightedEnvelope_zero]
  have hy:yang r s t=1:=by
    rcases h with h|h|h <;> subst_vars <;> simp [yang,Nat.factorial_zero,Nat.add_comm] <;> (try field_simp) <;> (try ring) <;> simp [Nat.factorial_ne_zero]
  apply le_antisymm
  · rw [← he]; exact maximalVolumeSq_le_weightedEnvelope r s t
  · rw [← hy]; exact maxVolume_yang_lower r s t

theorem transferConstant_actual_envelope (r s t:ℕ) (hr:0<r) (hs:0<s) (ht:0<t) :
    transferConstant (2*(r+s+t)) (2*r) (2*s) (2*t)
      (particleR (r+s+t) r) (particleR (r+s+t) s) (particleR (r+s+t) t)≤
      weightedEnvelope r s t/maximalVolumeSq (2*(r+s+t)) (2*r) (2*s) (2*t) :=
  transferConstant_le_envelope r s t hr hs ht maximalVolumeSq_le_weightedEnvelope

theorem transferConstant_actual_sqrt_bound (r s t:ℕ) (hr:0<r) (hrs:r≤s) (hst:s≤t) :
    transferConstant (2*(r+s+t)) (2*r) (2*s) (2*t) (particleR (r+s+t) r)
      (particleR (r+s+t) s) (particleR (r+s+t) t)≤Real.exp 4*Real.sqrt (3*(r:ℝ)) :=
  transferConstant_ordered_sqrt_bound r s t hr hrs hst maximalVolumeSq_le_weightedEnvelope

end YangEvenCuts
