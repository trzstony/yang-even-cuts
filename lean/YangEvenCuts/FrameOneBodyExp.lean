import YangEvenCuts.FrameOneBodyEigen
import YangEvenCuts.WickOneBodyWeight

namespace YangEvenCuts
section General
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem clm_exp_eigen (A:E→L[ℂ] E) (x:E) (lam:ℂ) (h:A x=lam • x) :
    (NormedSpace.exp A : E→L[ℂ] E) x=Complex.exp lam • x := by
  have hp (k:ℕ): (A^k) x=lam^k • x := by
    induction k with
    | zero=>simp
    | succ k ih=>rw [pow_succ',ContinuousLinearMap.mul_apply,ih,map_smul,h,smul_smul,pow_succ]
  have hs:HasSum (fun k:ℕ=>(k.factorial:ℂ)⁻¹ • A^k) (NormedSpace.exp A):=by
    rw [NormedSpace.exp_eq_tsum ℂ]
    exact (NormedSpace.expSeries_summable' A).hasSum
  have hA:HasSum (fun k:ℕ=>(k.factorial:ℂ)⁻¹ • ((A^k) x)) ((NormedSpace.exp A) x):=by
    simpa using (ContinuousLinearMap.apply ℂ _ x).hasSum hs
  simp_rw [hp,smul_smul] at hA
  have hlam:HasSum (fun k:ℕ=>(k.factorial:ℂ)⁻¹ * lam^k) (Complex.exp lam):=by
    rw [Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum ℂ]
    exact (NormedSpace.expSeries_summable' lam).hasSum
  exact hA.unique (hlam.smul_const x)
end General

open scoped BigOperators
section
variable {n:ℕ}
variable {H:Matrix (Fin (2*n)) (Fin (2*n)) ℂ}

theorem physicalOneBody_exp_frameWord (hH:H.IsHermitian) (α:ℝ) (L:List (Fin (2*n))) :
    (NormedSpace.exp ((α:ℂ) • wickCLM (physicalOneBody H)):WickCLM (2*n))
      (frameWord (hermitianFrame hH) L)=
    ((Real.exp (α*(L.map hH.eigenvalues).sum):ℝ):ℂ) • frameWord (hermitianFrame hH) L := by
  let A:WickCLM (2*n):=(α:ℂ) • wickCLM (physicalOneBody H)
  let x:=frameWord (hermitianFrame hH) L
  let c:ℝ:=(L.map hH.eigenvalues).sum
  have hc : (L.map fun i=>(hH.eigenvalues i:ℂ)).sum=(c:ℂ) := by
    change _ = ((L.map hH.eigenvalues).sum:ℂ)
    induction L with
    | nil=>simp
    | cons i L ih=>simp [ih]
  have h:A x=((α*c:ℝ):ℂ) • x := by
    rw [show A=(α:ℂ) • wickCLM (physicalOneBody H) from rfl,ContinuousLinearMap.smul_apply,wickCLM_apply]
    change (α:ℂ) • physicalOneBody H (frameWord (hermitianFrame hH) L)=_
    rw [physicalOneBody_frameWord,hc,smul_smul,Complex.ofReal_mul]
  have hh:=clm_exp_eigen A x ((α*c:ℝ):ℂ) h
  rw [←Complex.ofReal_exp] at hh
  exact hh

end
end YangEvenCuts
