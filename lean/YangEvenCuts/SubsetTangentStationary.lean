import YangEvenCuts.SubsetTangentGlobal
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance tangentRealIP : InnerProductSpace ℝ E:=InnerProductSpace.complexToReal

theorem subsetTangent_real (x:E) (P:ℝ→E) (D:E) (A:ℝ)
    (hD:HasDerivAt P D 0) (hA:0≤A)
    (hmax:∀ θ,‖Inner.inner ℂ x (P θ)‖≤A*‖P θ‖)
    (heq:‖Inner.inner ℂ x (P 0)‖=A*‖P 0‖):
    (star (Inner.inner ℂ x (P 0))*Inner.inner ℂ x D).re=A^2*(Inner.inner ℂ (P 0) D).re:=by
  let T: E →L[ℝ] ℂ:=(innerSL ℂ x).restrictScalars ℝ
  have hT:HasDerivAt (fun θ:ℝ=>Inner.inner ℂ x (P θ)) (Inner.inner ℂ x D) 0:=
    T.hasFDerivAt.comp_hasDerivAt 0 hD
  let F:=fun θ:ℝ=>‖Inner.inner ℂ x (P θ)‖^2-A^2*‖P θ‖^2
  have hf:HasDerivAt F
      (2*(star (Inner.inner ℂ x (P 0))*Inner.inner ℂ x D).re-A^2*(2*(Inner.inner ℂ (P 0) D).re)) 0:=by
    have h1:=hT.norm_sq
    have h2:=hD.norm_sq
    rw [Complex.inner,mul_comm (Inner.inner ℂ x D),←Complex.star_def] at h1
    change HasDerivAt (fun y=>‖P y‖^2) (2*(Inner.inner ℂ (P 0) D).re) 0 at h2
    exact h1.sub (h2.const_mul (A^2))
  have h0:F 0=0:=by unfold F; rw [heq]; ring
  have hm:IsLocalMax F 0:=by
    apply Filter.Eventually.of_forall
    intro θ
    rw [h0]
    unfold F
    have H:‖Inner.inner ℂ x (P θ)‖^2≤(A*‖P θ‖)^2:=by gcongr; exact hmax θ
    nlinarith only [H]
  have hz:=hm.hasDerivAt_eq_zero hf
  linarith only [hz]

end YangEvenCuts
