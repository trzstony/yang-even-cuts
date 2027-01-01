import YangEvenCuts.TransportLogWindow
namespace YangEvenCuts
attribute [local irreducible] twoFormLower pairCentralProj spectralDiag transportSymbol
set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
theorem transportExtendedRoot_exp {n:ℕ} (w:Form (2*n) 2) (R eps c:ℝ)
    (heps:eps≤1/2) (x:PlaneFock n) (hx:pairCentralProj (twoFormLower w) R eps x=x):
    transportExtendedRoot w R eps c x=
      (c:ℂ) • transportSymbol (twoFormLower w) (fun z=>(Real.exp (Real.log ((z-1)/R)/2):ℂ)) x:=by
  unfold transportExtendedRoot
  exact @transportExtendedRoot_exp_generic (PlaneFock n) _ _ _ (twoFormLower w) R eps c heps x hx
end YangEvenCuts
