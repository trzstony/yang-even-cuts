import YangEvenCuts.VolumeHessianOperator
import YangEvenCuts.MaximumAttainment

/-! At the maximizing triple the analytic concentration product
is bounded for the actual normalized direct-sum vector. -/
namespace YangEvenCuts
open scoped InnerProductSpace
noncomputable local instance realHilbertPNH (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal
local instance finiteHilbertPNH (d k:ℕ) : FiniteDimensional ℝ (HilbertForm d k) :=
  FiniteDimensional.trans ℝ ℂ (HilbertForm d k)
section
variable {r s t:ℕ}
local notation "d" => 2*(r+s+t)
local notation "X" => HilbertForm d (2*r)
local notation "Y" => HilbertForm d (2*s)
local notation "Z" => HilbertForm d (2*t)
local notation "H" => RealThreeSum X Y Z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 150000 in
theorem physical_normalized_hessian
    (x:X) (y:Y) (z:Z) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:(volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re=maxVolume d (2*r) (2*s) (2*t)) :
    let S := volumeHessian (r:=r) (s:=s) (t:=t) (maxVolume d (2*r) (2*s) (2*t)) x y z
    let ξ : H := (Real.sqrt 3)⁻¹ • realThreeVec x y z
    ‖ξ‖=1 ∧ S.IsSymmetric ∧ S ξ=ξ ∧
      (∀ p:H, ⟪ξ,p⟫_ℝ=0 → ⟪p,S p⟫_ℝ≤‖p‖^2/2) ∧ (∀ p:H, ‖S p‖≤‖p‖) := by
  let M := maxVolume d (2*r) (2*s) (2*t)
  let ξ : H := (Real.sqrt 3)⁻¹ • realThreeVec x y z
  have hM : 0<M := maxVolume_pos r s t
  have hmax (x':X) (y':Y) (z':Z) (hx':‖x'‖=1) (hy':‖y'‖=1) (hz':‖z'‖=1) :
      ‖volume3 (WithLp.ofLp x') (WithLp.ofLp y') (WithLp.ofLp z')‖≤M := by
    rw [volume3_fullVolume]
    exact maxVolume_upper (by omega) (by omega) (by omega) x' y' z' hx' hy' hz'
  obtain ⟨hS,hSbound,htop,hgap,_⟩ := volumeHessian_properties (r:=r) (s:=s) (t:=t) M hM hmax x y z hx hy hz he
  have heN : ‖realThreeVec x y z‖=Real.sqrt 3 := by
    have hs : ‖realThreeVec x y z‖^2=3 := by
      rw [threeSum_sq_norm]; change ‖x‖^2+‖y‖^2+‖z‖^2=3; rw [hx,hy,hz]; norm_num
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt hs)
  have hξ : ‖ξ‖=1 := by
    change ‖(Real.sqrt 3)⁻¹ • realThreeVec x y z‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),heN,inv_mul_cancel₀ (by positivity)]
  have htop' : volumeHessian (r:=r) (s:=s) (t:=t) M x y z ξ=ξ := by
    dsimp only [ξ]
    rw [map_smul,htop]
  have hgap' (p:H) (hp:⟪ξ,p⟫_ℝ=0) : ⟪p,volumeHessian (r:=r) (s:=s) (t:=t) M x y z p⟫_ℝ≤‖p‖^2/2 := by
    rw [← hS p p]
    apply hgap p
    change ⟪(Real.sqrt 3)⁻¹ • realThreeVec x y z,p⟫_ℝ=0 at hp
    rw [inner_smul_left,conj_trivial] at hp
    exact (mul_eq_zero.mp hp).resolve_left (by positivity)
  exact ⟨hξ,hS,htop',hgap',hSbound⟩

end
end YangEvenCuts
