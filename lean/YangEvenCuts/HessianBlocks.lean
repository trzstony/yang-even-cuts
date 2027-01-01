import YangEvenCuts.HessianMaximum
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Riesz operators for the three off-diagonal real Hessian blocks. -/
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {U V:Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable def bilinRiesz (B:U →ₗ[ℝ] V →ₗ[ℝ] ℝ) : U →ₗ[ℝ] V where
  toFun u := (InnerProductSpace.toDual ℝ V).symm (LinearMap.toContinuousLinearMap (B u))
  map_add' u v := by
    rw [map_add,map_add,map_add]
  map_smul' a u := by
    rw [map_smul,map_smul,map_smul]
    rfl

theorem bilinRiesz_inner (B:U →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u:U) (v:V) :
    ⟪bilinRiesz B u,v⟫_ℝ=B u v :=
  InnerProductSpace.toDual_symm_apply

theorem bilinRiesz_contract (B:U →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB:∀ u v, |B u v|≤‖u‖*‖v‖) (u:U) :
    ‖bilinRiesz B u‖≤‖u‖ := by
  let v := bilinRiesz B u
  have h := (le_abs_self _).trans (hB u v)
  rw [← bilinRiesz_inner B,show bilinRiesz B u=v from rfl,real_inner_self_eq_norm_sq] at h
  by_cases hv:v=0
  · change ‖v‖≤‖u‖; rw [hv,norm_zero]; exact norm_nonneg _
  · have hh : 0<‖v‖ := norm_pos_iff.mpr hv
    change ‖v‖≤‖u‖
    exact (le_of_mul_le_mul_right (by simpa [pow_two] using h) hh)

theorem bilinRiesz_attains (B:U →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB:∀ u v, |B u v|≤‖u‖*‖v‖)
    (u:U) (v:V) (hu:‖u‖=1) (hv:‖v‖=1) (h:B u v=1) :
    bilinRiesz B u=v := by
  have hc := bilinRiesz_contract B hB u
  rw [hu] at hc
  have hc' := pow_le_pow_left₀ (norm_nonneg _) hc 2
  have hi := bilinRiesz_inner B u v
  rw [h] at hi
  have hn : ‖bilinRiesz B u-v‖^2=0 := by
    rw [norm_sub_sq_real,hi,hv]
    nlinarith [sq_nonneg ‖bilinRiesz B u-v‖,norm_sub_sq_real (bilinRiesz B u) v]
  have hh : ‖bilinRiesz B u-v‖=0 := by nlinarith [norm_nonneg (bilinRiesz B u-v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hh)

theorem bilinRiesz_flip_adjoint (B:U →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    LinearMap.adjoint (bilinRiesz B)=bilinRiesz B.flip := by
  ext v
  apply ext_inner_right ℝ
  intro u
  rw [LinearMap.adjoint_inner_left,real_inner_comm (bilinRiesz B u) v,bilinRiesz_inner,bilinRiesz_inner]
  rfl

end

section
variable {U V W:Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

noncomputable def slot12 (B:RealTrilinear U V W) (z:W) : U →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun u := {toFun:=fun v => B u v z, map_add':=by intros; simp, map_smul':=by intros; simp}
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

noncomputable def slot13 (B:RealTrilinear U V W) (y:V) : U →ₗ[ℝ] W →ₗ[ℝ] ℝ where
  toFun u := B u y
  map_add' := by intros; simp
  map_smul' := by intros; simp

noncomputable def slot23 (B:RealTrilinear U V W) (x:U) : V →ₗ[ℝ] W →ₗ[ℝ] ℝ := B x

theorem slot12_bound (B:RealTrilinear U V W)
    (hB:∀ u v w, |B u v w|≤‖u‖*‖v‖*‖w‖) (z:W) (hz:‖z‖=1) :
    ∀ u v, |slot12 B z u v|≤‖u‖*‖v‖ := by intro u v; simpa [slot12,hz] using hB u v z

theorem slot13_bound (B:RealTrilinear U V W)
    (hB:∀ u v w, |B u v w|≤‖u‖*‖v‖*‖w‖) (y:V) (hy:‖y‖=1) :
    ∀ u w, |slot13 B y u w|≤‖u‖*‖w‖ := by intro u w; simpa [slot13,hy] using hB u y w

theorem slot23_bound (B:RealTrilinear U V W)
    (hB:∀ u v w, |B u v w|≤‖u‖*‖v‖*‖w‖) (x:U) (hx:‖x‖=1) :
    ∀ v w, |slot23 B x v w|≤‖v‖*‖w‖ := by intro v w; simpa [slot23,hx] using hB x v w

/-- Every single-slot first variation equals the inner product with the
corresponding maximizing unit vector. -/
theorem trilinear_stationarity (B:RealTrilinear U V W)
    (hB:∀ u v w, |B u v w|≤‖u‖*‖v‖*‖w‖)
    (x:U) (y:V) (z:W) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (hm:B x y z=1) :
    (∀ u, B u y z=⟪x,u⟫_ℝ) ∧
    (∀ v, B x v z=⟪y,v⟫_ℝ) ∧ (∀ w, B x y w=⟪z,w⟫_ℝ) := by
  have h12 := slot12_bound B hB z hz
  have h13 := slot13_bound B hB y hy
  have h21 := bilinRiesz_attains (slot12 B z) h12 x y hx hy hm
  have h12' := bilinRiesz_attains (slot12 B z).flip (fun v u => by
    simpa [LinearMap.flip_apply,mul_comm] using h12 u v) y x hy hx hm
  have h31 := bilinRiesz_attains (slot13 B y) h13 x z hx hz hm
  refine ⟨?_,?_,?_⟩
  · intro u
    have h := bilinRiesz_inner (slot12 B z).flip y u
    rw [h12'] at h
    exact h.symm
  · intro v
    have h := bilinRiesz_inner (slot12 B z) x v
    rw [h21] at h
    exact h.symm
  · intro w
    have h := bilinRiesz_inner (slot13 B y) x w
    rw [h31] at h
    exact h.symm

end
end YangEvenCuts
