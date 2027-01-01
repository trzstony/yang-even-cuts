import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! The exact second variation at a real trilinear maximum. Symmetric
perturbations cancel odd terms before taking a scalar one-sided limit. -/
namespace YangEvenCuts
open scoped InnerProductSpace Topology
open Set Filter

theorem quadratic_coefficient_upper (a b c q:ℝ)
    (ha:0≤a) (hb:0≤b) (hc:0≤c)
    (h:∀ u:ℝ, 1+q*u^2≤Real.sqrt ((1+a*u^2)*(1+b*u^2)*(1+c*u^2))) :
    q≤(a+b+c)/2 := by
  by_contra! hq
  have hq0 : 0≤q := by linarith
  let f : ℝ→ℝ := fun t => a+b+c-2*q+(a*b+a*c+b*c-q^2)*t+a*b*c*t^2
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hpos (t:ℝ) (ht:0<t) : 0≤f t := by
    let u := Real.sqrt t
    have hu : u^2=t := Real.sq_sqrt ht.le
    have hh := h u
    rw [hu] at hh
    have hnon : 0≤1+q*t := by positivity
    have hr : 0≤(1+a*t)*(1+b*t)*(1+c*t) := by positivity
    have hsq := pow_le_pow_left₀ hnon hh 2
    rw [Real.sq_sqrt hr] at hsq
    apply nonneg_of_mul_nonneg_right _ ht
    dsimp [f]
    nlinarith only [hsq]
  have hlim : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)) :=
    hf.continuousAt.continuousWithinAt
  have hlast : 0≤f 0 := ge_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hpos t ht)
  dsimp [f] at hlast
  linarith

section
variable {U V W:Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]

abbrev RealTrilinear (U V W:Type*) [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] :=
  U →ₗ[ℝ] V →ₗ[ℝ] W →ₗ[ℝ] ℝ

theorem real_trilinear_even_expansion (B:RealTrilinear U V W)
    (x u:U) (y v:V) (z w:W) (τ:ℝ) :
    (B (x+τ • u) (y+τ • v) (z+τ • w)+
      B (x+(-τ) • u) (y+(-τ) • v) (z+(-τ) • w))/2 =
     B x y z+τ^2*(B u v z+B u y w+B x v w) := by
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem orthogonal_perturb_norm_sq {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x u:E) (hx:‖x‖=1) (hu:⟪x,u⟫_ℝ=0) (τ:ℝ) :
    ‖x+τ • u‖^2=1+τ^2*‖u‖^2 := by
  rw [norm_add_sq_real,inner_smul_right,hu,hx,norm_smul,Real.norm_eq_abs, mul_pow,sq_abs]
  ring

/-- The precise second-order coefficient bound in the three slot lines'
real orthogonal complement. No differentiation under a maximum is assumed. -/
theorem maximum_second_variation (B:RealTrilinear U V W)
    (hB:∀ u v w, |B u v w|≤‖u‖*‖v‖*‖w‖)
    (x u:U) (y v:V) (z w:W) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (hmax:B x y z=1) (hu:⟪x,u⟫_ℝ=0) (hv:⟪y,v⟫_ℝ=0) (hw:⟪z,w⟫_ℝ=0) :
    B u v z+B u y w+B x v w≤(‖u‖^2+‖v‖^2+‖w‖^2)/2 := by
  apply quadratic_coefficient_upper _ _ _ _ (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
  intro τ
  have hN (t:ℝ) :
      ‖x+t • u‖*‖y+t • v‖*‖z+t • w‖=
      Real.sqrt ((1+‖u‖^2*t^2)*(1+‖v‖^2*t^2)*(1+‖w‖^2*t^2)) := by
    have h1 := orthogonal_perturb_norm_sq x u hx hu t
    have h2 := orthogonal_perturb_norm_sq y v hy hv t
    have h3 := orthogonal_perturb_norm_sq z w hz hw t
    rw [mul_comm (‖u‖^2),mul_comm (‖v‖^2),mul_comm (‖w‖^2),← h1,← h2,← h3,← mul_pow,← mul_pow,
      Real.sqrt_sq (by positivity)]
  have h1 := (le_abs_self _).trans (hB (x+τ • u) (y+τ • v) (z+τ • w))
  have h2 := (le_abs_self _).trans (hB (x+(-τ) • u) (y+(-τ) • v) (z+(-τ) • w))
  rw [hN] at h1 h2
  rw [neg_sq] at h2
  have h := real_trilinear_even_expansion B x u y v z w τ
  rw [hmax] at h
  linarith

end
end YangEvenCuts
