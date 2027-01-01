import YangEvenCuts.TransportGaussianMinScale
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
namespace YangEvenCuts
noncomputable def transportCovQuadratic (R S C:ℝ) (p:ℝ × ℝ):ℝ :=
  R*p.1^2+2*C*p.1*p.2+S*p.2^2
noncomputable def transportHeatSymbol (R S C z:ℝ) (p:ℝ × ℝ):ℂ :=
  (Real.exp (-z^2*transportCovQuadratic R S C p/2):ℂ)

theorem transportHeatSymbol_hasDeriv (R S C z:ℝ) (p:ℝ × ℝ):
    HasDerivAt (fun t=>transportHeatSymbol R S C t p)
      (((-z*transportCovQuadratic R S C p:ℝ):ℂ)*transportHeatSymbol R S C z p) z:=by
  unfold transportHeatSymbol
  have hi:HasDerivAt (fun z:ℝ=> -z^2*transportCovQuadratic R S C p/2) (-z*transportCovQuadratic R S C p) z:=by
    convert ((((hasDerivAt_id z).pow 2).neg).mul_const (transportCovQuadratic R S C p)).div_const 2 using 1 <;> simp [id] <;> ring
  have h:=hi.exp
  have h' := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z h
  change HasDerivAt (⇑Complex.ofRealCLM ∘ fun t:ℝ=>Real.exp (-t^2*transportCovQuadratic R S C p/2)) _ z
  convert h' using 1 <;> simp [Complex.ofReal_mul] <;> ring
end YangEvenCuts
