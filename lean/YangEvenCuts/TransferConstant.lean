import YangEvenCuts.MaximumAttainment

/-! The finite maximum K_* of the six ordered degree transfers. -/
namespace YangEvenCuts
open scoped BigOperators
noncomputable def transferRatio (d k l m:ℕ) (R₁ R₂:ℝ) (h:ℕ) : ℝ :=
  (R₁/R₂)^h * maximalVolumeSq d (2*h+k) (l-2*h) m / maximalVolumeSq d k l m

noncomputable def slotTransferMax (d k l m:ℕ) (R₁ R₂:ℝ) : ℝ :=
  (Finset.range (l/2+1)).sup' (by simp) (transferRatio d k l m R₁ R₂)

noncomputable def transferConstant (d k l m:ℕ) (R₁ R₂ R₃:ℝ) : ℝ :=
  max (max (slotTransferMax d k l m R₁ R₂) (slotTransferMax d l k m R₂ R₁))
    (max (max (slotTransferMax d k m l R₁ R₃) (slotTransferMax d m k l R₃ R₁))
      (max (slotTransferMax d l m k R₂ R₃) (slotTransferMax d m l k R₃ R₂)))

theorem slotTransferMax_bound (d k l m:ℕ) (R₁ R₂:ℝ) (h q:ℕ) (he:2*h+q=l) :
    (R₁/R₂)^h * maximalVolumeSq d (2*h+k) q m / maximalVolumeSq d k l m≤slotTransferMax d k l m R₁ R₂ := by
  have hmem : h∈Finset.range (l/2+1) := Finset.mem_range.mpr (by omega)
  have hs := Finset.le_sup' (f:=transferRatio d k l m R₁ R₂) hmem
  unfold transferRatio at hs
  rw [show l-2*h=q by omega] at hs
  exact hs

theorem transferConstant_ge_slots (d k l m:ℕ) (R₁ R₂ R₃:ℝ) :
    slotTransferMax d k l m R₁ R₂≤transferConstant d k l m R₁ R₂ R₃ ∧
    slotTransferMax d l k m R₂ R₁≤transferConstant d k l m R₁ R₂ R₃ ∧
    slotTransferMax d k m l R₁ R₃≤transferConstant d k l m R₁ R₂ R₃ ∧
    slotTransferMax d m k l R₃ R₁≤transferConstant d k l m R₁ R₂ R₃ ∧
    slotTransferMax d l m k R₂ R₃≤transferConstant d k l m R₁ R₂ R₃ ∧
    slotTransferMax d m l k R₃ R₂≤transferConstant d k l m R₁ R₂ R₃ := by
  unfold transferConstant
  simp only [le_max_iff,le_refl,true_or,or_true,and_self]

theorem transferConstant_ge_one (d k l m:ℕ) (R₁ R₂ R₃:ℝ) (hM:0<maxVolume d k l m) :
    1≤transferConstant d k l m R₁ R₂ R₃ := by
  have hh := slotTransferMax_bound d k l m R₁ R₂ 0 l (by simp)
  simp only [pow_zero,mul_zero,zero_add,add_zero,Nat.sub_zero,one_mul,maximalVolumeSq] at hh
  rw [div_self (pow_ne_zero _ hM.ne')] at hh
  exact hh.trans (transferConstant_ge_slots d k l m R₁ R₂ R₃).1

noncomputable def particleR (n r:ℕ) : ℝ := (r:ℝ)*(1-r/(n:ℝ))

theorem particleR_pos {n r:ℕ} (hr:0<r) (hn:r<n) : 0<particleR n r := by
  unfold particleR
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hh : (r:ℝ)/(n:ℝ)<1 := (div_lt_one hn').mpr (by exact_mod_cast hn)
  positivity

end YangEvenCuts
