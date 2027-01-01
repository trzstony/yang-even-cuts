import YangEvenCuts.MajoranaHistoryCompression
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem symmetric_power_quadratic (A:EndOp E) (hA:A.IsSymmetric) (x:E) (m:ℕ) :
    (⟪x,(A^m) x⟫_ℂ).re =
      ∑ i:Fin (Module.finrank ℂ E), (hA.eigenvalues rfl i)^m*‖(hA.eigenvectorBasis rfl).repr x i‖^2 := by
  let B:=hA.eigenvectorBasis rfl
  have hdiag:∀ i:Fin (Module.finrank ℂ E), B.repr ((A^m) x) i=(hA.eigenvalues rfl i:ℂ)^m*B.repr x i:=by
    intro i
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',mul_apply_eq_comp,show B.repr (A ((A^m) x)) i=(hA.eigenvalues rfl i:ℂ)*B.repr ((A^m) x) i from hA.eigenvectorBasis_apply_self_apply rfl _ _,
        ih,pow_succ',mul_assoc]
  rw [← B.repr.inner_map_map,PiLp.inner_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hdiag i]
  simp only [RCLike.inner_apply,starRingEnd_apply]
  let c:=B.repr x i
  rw [show (hA.eigenvalues rfl i:ℂ)^m*c*star c=(hA.eigenvalues rfl i:ℂ)^m*(c*star c) by ring]
  rw [show c*star c=(‖c‖^2:ℂ) from Complex.mul_conj' c]
  change ((hA.eigenvalues rfl i:ℂ)^m*(‖c‖^2:ℂ)).re=_
  simp only [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
  rfl

theorem symmetric_power_jensen (A:EndOp E) (hA:A.IsSymmetric) (x:E) (hx:‖x‖=1) (m:ℕ) (hm:Even m) :
    (⟪x,A x⟫_ℂ).re^m≤(⟪x,(A^m) x⟫_ℂ).re := by
  have he:=symmetric_power_quadratic A hA x 1
  simp only [pow_one] at he
  rw [he,symmetric_power_quadratic A hA x m]
  let B:=hA.eigenvectorBasis rfl
  let w:=fun i:Fin (Module.finrank ℂ E)=>‖B.repr x i‖^2
  have hw:∑ i,w i=1:=by
    unfold w
    rw [← EuclideanSpace.norm_sq_eq,B.repr.norm_map,hx,one_pow]
  have hj:ConvexOn ℝ Set.univ (fun t:ℝ=>t^m):=hm.convexOn_pow
  have hh:=hj.map_sum_le (t:=Finset.univ) (w:=w) (p:=hA.eigenvalues rfl)
    (fun i _=>sq_nonneg _) hw (fun i _=>Set.mem_univ _)
  simp only [smul_eq_mul] at hh
  convert hh using 1 <;> (first | congr 1; apply Finset.sum_congr rfl; intro i _; ring | apply Finset.sum_congr rfl; intro i _; ring)

end
end YangEvenCuts
