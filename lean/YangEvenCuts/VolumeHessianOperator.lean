import YangEvenCuts.HessianContraction

/-! Lemma 4.2's actual real Hessian on the three determinant spaces. -/
namespace YangEvenCuts
open scoped InnerProductSpace
noncomputable local instance realHilbertForm2 (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal
local instance realHilbertFormFinite (d k:ℕ) : FiniteDimensional ℝ (HilbertForm d k) :=
  FiniteDimensional.trans ℝ ℂ (HilbertForm d k)

section
variable {r s t:ℕ}
local notation "X" => HilbertForm (2*(r+s+t)) (2*r)
local notation "Y" => HilbertForm (2*(r+s+t)) (2*s)
local notation "Z" => HilbertForm (2*(r+s+t)) (2*t)

noncomputable def volumeHessian (M:ℝ) (x:X) (y:Y) (z:Z) :
    RealThreeSum X Y Z →ₗ[ℝ] RealThreeSum X Y Z :=
  blockHessian (realVolume M) x y z

theorem volumeHessian_properties (M:ℝ) (hM:0<M)
    (hmax:∀ (x:X) (y:Y) (z:Z), ‖x‖=1 → ‖y‖=1 → ‖z‖=1 →
      ‖volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)‖≤M)
    (x:X) (y:Y) (z:Z) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:(volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re=M) :
    (volumeHessian M x y z).IsSymmetric ∧
    (∀ p, ‖volumeHessian M x y z p‖≤‖p‖) ∧
    volumeHessian M x y z (realThreeVec x y z)=realThreeVec x y z ∧
    (∀ p, ⟪realThreeVec x y z,p⟫_ℝ=0 →
      ⟪volumeHessian M x y z p,p⟫_ℝ≤‖p‖^2/2) ∧
    (∀ p, volumeHessian M x y z p=p → ∃ a:ℝ,p=a • realThreeVec x y z) := by
  have hB := realVolume_bound M hM hmax
  have hm : realVolume M x y z=1 := by rw [realVolume_apply,he,div_self hM.ne']
  exact ⟨blockHessian_symmetric _ _ _ _,blockHessian_contract _ hB _ _ _ hx hy hz,
    blockHessian_top _ hB _ _ _ hx hy hz hm,blockHessian_gap _ hB _ _ _ hx hy hz hm,
    blockHessian_simple_one _ hB _ _ _ hx hy hz hm⟩

#print axioms volumeHessian_properties
end
end YangEvenCuts
