import YangEvenCuts.PhysicalWeightedHessian
import YangEvenCuts.HessianDiagonalization

/-! At the maximizing triple the analytic concentration product
is bounded for the actual normalized direct-sum vector. -/
namespace YangEvenCuts
open scoped InnerProductSpace
noncomputable local instance realHilbertPC (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal
local instance finiteHilbertPC (d k:ℕ) : FiniteDimensional ℝ (HilbertForm d k) :=
  FiniteDimensional.trans ℝ ℂ (HilbertForm d k)
section
variable {r s t:ℕ}
local notation "d" => 2*(r+s+t)
local notation "X" => HilbertForm d (2*r)
local notation "Y" => HilbertForm d (2*s)
local notation "Z" => HilbertForm d (2*t)
local notation "H" => RealThreeSum X Y Z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000 in
theorem physical_concentration_weighted_norm (w:Form d 2) (hw:IsUnit w)
    (R₁ R₂ R₃ a:ℝ) (hR₁:0<R₁) (hR₂:0<R₂) (hR₃:0<R₃)
    (h₁:2*a/Real.sqrt R₁≤orderedRadius) (h₂:2*a/Real.sqrt R₂≤orderedRadius)
    (h₃:2*a/Real.sqrt R₃≤orderedRadius)
    (x:X) (y:Y) (z:Z) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (v:ℝ) (ht:v∈Set.Icc 0 a) (p:H) :
    ‖directGramExp (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ v
      (volumeHessian (r:=r) (s:=s) (t:=t) (maxVolume d (2*r) (2*s) (2*t)) x y z p)‖≤
    Real.sqrt (8*transferConstant d (2*r) (2*s) (2*t) R₁ R₂ R₃)*
      ‖directGramExp (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ v p‖ := by
  have hM := maxVolume_pos r s t
  have hK := transferConstant_ge_one d (2*r) (2*s) (2*t) R₁ R₂ R₃ hM
  have hK0 : 0≤transferConstant d (2*r) (2*s) (2*t) R₁ R₂ R₃ :=
    le_trans zero_le_one hK
  have hu₁ : 2*v/Real.sqrt R₁∈Set.Icc 0 orderedRadius :=
    ⟨div_nonneg (mul_nonneg (by norm_num) ht.1) (Real.sqrt_nonneg _),(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (by norm_num)) (Real.sqrt_nonneg _)).trans h₁⟩
  have hu₂ : 2*v/Real.sqrt R₂∈Set.Icc 0 orderedRadius :=
    ⟨div_nonneg (mul_nonneg (by norm_num) ht.1) (Real.sqrt_nonneg _),(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (by norm_num)) (Real.sqrt_nonneg _)).trans h₂⟩
  have hu₃ : 2*v/Real.sqrt R₃∈Set.Icc 0 orderedRadius :=
    ⟨div_nonneg (mul_nonneg (by norm_num) ht.1) (Real.sqrt_nonneg _),(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (by norm_num)) (Real.sqrt_nonneg _)).trans h₃⟩
  have hh := volumeHessian_weighted (r:=r) (s:=s) (t:=t) w hw R₁ R₂ R₃ (2*v) hR₁ hR₂ hR₃ hu₁ hu₂ hu₃ x y z hx hy hz p
  have hp := directGramExp_norm (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ (2*v) hR₁ hR₂ hR₃ p
  have hSp := directGramExp_norm (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ (2*v) hR₁ hR₂ hR₃
    (volumeHessian (r:=r) (s:=s) (t:=t) (maxVolume d (2*r) (2*s) (2*t)) x y z p)
  rw [show 2*v/2=v by ring] at hp hSp
  rw [← hSp,← hp] at hh
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) hK0)]
  exact hh
end
end YangEvenCuts
