import YangEvenCuts.OrderedPowerODE
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Positive comparison for the ordered-power ODE at nilpotent cutoff.
A downward derivative induction on T^m x replaces iterating the positive
integral map in the manuscript; it is the same positivity argument, with
no convergence or infinite-series hypothesis. -/
namespace YangEvenCuts
open Set
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem nilpotent_positive_ode (T:EndOp E) (a:ℝ) (ha:0≤a)
    (F G G' : E→ℝ→ℝ)
    (hF : ∀ x u, HasDerivAt (F x) (G x u) u)
    (hG : ∀ x u, HasDerivAt (G x) (G' x u) u)
    (hres : ∀ x u, u∈Icc 0 a → F (T x) u≤G' x u)
    (h0 : ∀ x,0≤F x 0) (h1:∀ x,0≤G x 0)
    (hzero:∀ u, F 0 u=0) (m:ℕ) (x:E) (hx:(T^m) x=0)
    (u:ℝ) (hu:u∈Icc 0 a) : 0≤F x u := by
  induction m generalizing x u with
  | zero =>
    have he:x=0 := by simpa using hx
    rw [he,hzero]
  | succ m ih =>
    have hx' : (T^m) (T x)=0 := by rw [← mul_apply_eq_comp,← pow_succ,hx]
    have hGn : ∀ v∈Icc 0 a, 0≤G' x v := by
      intro v hv
      exact (ih (T x) hx' v hv).trans (hres x v hv)
    have hGmono : MonotoneOn (G x) (Icc 0 a) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro v hv; exact (hG x v).continuousAt.continuousWithinAt
      · intro v hv; exact (hG x v).differentiableAt.differentiableWithinAt
      · intro v hv
        rw [(hG x v).deriv]
        exact hGn v (interior_subset hv)
    have hGpos : ∀ v∈Icc 0 a, 0≤G x v := by
      intro v hv
      exact (h1 x).trans (hGmono ⟨le_rfl,ha⟩ hv hv.1)
    have hFmono : MonotoneOn (F x) (Icc 0 a) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro v hv; exact (hF x v).continuousAt.continuousWithinAt
      · intro v hv; exact (hF x v).differentiableAt.differentiableWithinAt
      · intro v hv
        rw [(hF x v).deriv]
        exact hGpos v (interior_subset hv)
    exact (h0 x).trans (hFmono ⟨le_rfl,ha⟩ hu hu.1)

theorem orderedH_zero_input (T:EndOp E) (m:ℕ) (u:ℝ) :
    orderedH T m 0 u=0 := by simp [orderedH]

theorem orderedH_upper_comparison (T:EndOp E) (m:ℕ) (hnil:T^(m+1)=0)
    (a:ℝ) (ha:0≤a) (S S' S'' : E→ℝ→ℝ)
    (hS:∀ x u,HasDerivAt (S x) (S' x u) u)
    (hS':∀ x u,HasDerivAt (S' x) (S'' x u) u)
    (hres:∀ x u,u∈Icc 0 a → S (T x) u≤S'' x u)
    (h0:∀ x, ‖x‖^2≤S x 0) (h1:∀ x,0≤S' x 0)
    (hz:∀ u,S 0 u=0) (x:E) (u:ℝ) (hu:u∈Icc 0 a) :
    orderedH T m x u≤S x u := by
  let F := fun x u => S x u-orderedH T m x u
  let G := fun x u => S' x u-orderedHPrime T m x u
  let G' := fun x u => S'' x u-orderedH T m (T x) u
  have hF (x:E) (u:ℝ) : HasDerivAt (F x) (G x u) u :=
    (hS x u).sub (orderedH_hasDeriv T m x u)
  have hG (x:E) (u:ℝ) : HasDerivAt (G x) (G' x u) u :=
    (hS' x u).sub (orderedHPrime_hasDeriv T m x u hnil)
  have hR (x:E) (u:ℝ) (hu:u∈Icc 0 a) : F (T x) u≤G' x u := sub_le_sub_right (hres x u hu) _
  have hF0 (x:E) : 0≤F x 0 := by dsimp [F]; rw [orderedH_zero]; exact sub_nonneg.mpr (h0 x)
  have hG0 (x:E) : 0≤G x 0 := by dsimp [G]; rw [orderedHPrime_zero,sub_zero]; exact h1 x
  have hzero (u:ℝ) : F 0 u=0 := by dsimp [F]; rw [hz,orderedH_zero_input,sub_self]
  exact sub_nonneg.mp (nilpotent_positive_ode T a ha F G G' hF hG hR hF0 hG0 hzero (m+1) x
    (by rw [hnil,LinearMap.zero_apply]) u hu)

theorem orderedH_lower_comparison (T:EndOp E) (m:ℕ) (hnil:T^(m+1)=0)
    (a:ℝ) (ha:0≤a) (S S' S'' : E→ℝ→ℝ)
    (hS:∀ x u,HasDerivAt (S x) (S' x u) u)
    (hS':∀ x u,HasDerivAt (S' x) (S'' x u) u)
    (hres:∀ x u,u∈Icc 0 a → S'' x u≤S (T x) u)
    (h0:∀ x,S x 0≤‖x‖^2) (h1:∀ x,S' x 0≤0)
    (hz:∀ u,S 0 u=0) (x:E) (u:ℝ) (hu:u∈Icc 0 a) :
    S x u≤orderedH T m x u := by
  let F := fun x u => orderedH T m x u-S x u
  let G := fun x u => orderedHPrime T m x u-S' x u
  let G' := fun x u => orderedH T m (T x) u-S'' x u
  have hF (x:E) (u:ℝ) : HasDerivAt (F x) (G x u) u :=
    (orderedH_hasDeriv T m x u).sub (hS x u)
  have hG (x:E) (u:ℝ) : HasDerivAt (G x) (G' x u) u :=
    (orderedHPrime_hasDeriv T m x u hnil).sub (hS' x u)
  have hR (x:E) (u:ℝ) (hu:u∈Icc 0 a) : F (T x) u≤G' x u := sub_le_sub_left (hres x u hu) _
  have hF0 (x:E) : 0≤F x 0 := by dsimp [F]; rw [orderedH_zero]; exact sub_nonneg.mpr (h0 x)
  have hG0 (x:E) : 0≤G x 0 := by dsimp [G]; rw [orderedHPrime_zero]; exact sub_nonneg.mpr (h1 x)
  have hzero (u:ℝ) : F 0 u=0 := by dsimp [F]; rw [hz,orderedH_zero_input,sub_self]
  exact sub_nonneg.mp (nilpotent_positive_ode T a ha F G G' hF hG hR hF0 hG0 hzero (m+1) x
    (by rw [hnil,LinearMap.zero_apply]) u hu)

#print axioms orderedH_upper_comparison
#print axioms orderedH_lower_comparison
end
end YangEvenCuts
