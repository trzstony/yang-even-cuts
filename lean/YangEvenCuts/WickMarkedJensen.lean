import YangEvenCuts.WickMarkedSortedNumeric
import YangEvenCuts.MajoranaPowerJensen
import YangEvenCuts.WickIndependentExpectation

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem wickPositive_power_jensen (A:EndOp E) (hA:A.IsSymmetric)
    (hpos:∀ x:E,(⟪x,A x⟫_ℂ).re≥0) (x:E) (hx:‖x‖=1) (m:ℕ) :
    (⟪x,A x⟫_ℂ).re^m≤(⟪x,(A^m) x⟫_ℂ).re := by
  have he:=symmetric_power_quadratic A hA x 1
  simp only [pow_one] at he
  rw [he,symmetric_power_quadratic A hA x m]
  let B:=hA.eigenvectorBasis rfl
  let w:=fun i:Fin (Module.finrank ℂ E)=>‖B.repr x i‖^2
  have hw:∑ i,w i=1:=by
    unfold w
    rw [←EuclideanSpace.norm_sq_eq,B.repr.norm_map,hx,one_pow]
  have heig (i:Fin (Module.finrank ℂ E)) : 0≤hA.eigenvalues rfl i:=by
    have hh:=hpos (B i)
    rw [hA.apply_eigenvectorBasis rfl i,inner_smul_right,inner_self_eq_norm_sq_to_K] at hh
    simpa [B.orthonormal.1 i] using hh
  have hj:ConvexOn ℝ (Set.Ici 0) (fun t:ℝ=>t^m):=convexOn_pow m
  have hh:=hj.map_sum_le (t:=Finset.univ) (w:=w) (p:=hA.eigenvalues rfl)
    (fun i _=>sq_nonneg _) hw (fun i _=>heig i)
  simp only [smul_eq_mul] at hh
  convert hh using 1 <;> (first | congr 1; apply Finset.sum_congr rfl; intro i _; ring | apply Finset.sum_congr rfl; intro i _; ring)

noncomputable def wickPositiveFamily (g:ι→ℝ) (A:ι→EndOp E) : EndOp E :=
  ∑ i,(g i:ℂ) • (star (A i)*A i)

theorem wickPositiveFamily_symmetric (g:ι→ℝ) (A:ι→EndOp E) :
    (wickPositiveFamily g A).IsSymmetric := by
  have h:star (wickPositiveFamily g A)=wickPositiveFamily g A:=by
    simp [wickPositiveFamily,star_mul,star_smul,star_star]
  intro x y
  have hh:=LinearMap.adjoint_inner_right (wickPositiveFamily g A) x y
  rw [←LinearMap.star_eq_adjoint,h] at hh
  exact hh.symm

theorem wickPositiveFamily_quadratic (g:ι→ℝ) (A:ι→EndOp E) (x:E) :
    (⟪x,wickPositiveFamily g A x⟫_ℂ).re=∑ i,g i*‖A i x‖^2 := by
  unfold wickPositiveFamily
  rw [LinearMap.sum_apply,inner_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply,inner_smul_right,mul_apply_eq_comp,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
  simp [inner_self_eq_norm_sq_to_K,Complex.mul_re,←Complex.ofReal_pow]

theorem wickPositiveFamily_jensen_bound (g:ι→ℝ) (hg:∀ i,0≤g i) (A:ι→EndOp E) (x:E) (hx:‖x‖=1)
    {m:ℕ} (hm:0<m) (β:ℝ) (hβ:0≤β)
    (h: (⟪x,((wickPositiveFamily g A)^m) x⟫_ℂ).re≤(2:ℝ)^m*β^m) :
    ∑ i,g i*‖A i x‖^2≤2*β := by
  have hpos:∀ y:E,(⟪y,wickPositiveFamily g A y⟫_ℂ).re≥0:=by
    intro y
    rw [wickPositiveFamily_quadratic]
    exact Finset.sum_nonneg (fun i _=>mul_nonneg (hg i) (sq_nonneg _))
  have hh:=(wickPositive_power_jensen (wickPositiveFamily g A) (wickPositiveFamily_symmetric g A) hpos x hx m).trans h
  rw [wickPositiveFamily_quadratic,←mul_pow] at hh
  exact le_of_pow_le_pow_left₀ hm.ne' (by positivity) hh

end
end YangEvenCuts
