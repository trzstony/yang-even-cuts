import YangEvenCuts.TransportFiniteErrors
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators
set_option maxHeartbeats 500000
section
variable {ι:Type*} [Fintype ι]
theorem transport_ray_error_integrable (F:ℝ×ℝ→ℂ) (K:NNReal) (hF:LipschitzWith K F)
    (A:ℝ) (hb:∀ p,‖F p‖≤A) (a b c z:ℝ) (v:ℝ×ℝ) (k:Bool):
    Integrable (fun p=>transportRayError F v (transportTriangular a b c p) z k) transportNormalProd:=by
  have h₁:=transport_ray_fderiv_integrable F K hF a b c z k
  have h₂:=transport_ray_value_integrable F K hF A hb a b c z
  cases k
  · exact h₁.add (h₂.smul v.1)
  · exact h₁.add (h₂.smul v.2)

theorem transport_ray_error_weighted_integrable (F:ℝ×ℝ→ℂ) (K:NNReal) (hF:LipschitzWith K F)
    (A:ℝ) (hb:∀ p,‖F p‖≤A) (a b c z:ℝ) (v:ℝ×ℝ) (k:Bool):
    let T:=transportTriangular a b c
    Integrable (fun p=>(if k then (T p).2 else (T p).1) • transportRayError F v (T p) z k) transportNormalProd:=by
  dsimp only
  let T:=transportTriangular a b c
  let X:=fun p=>if k then (T p).2 else (T p).1
  have h₁:=transport_ray_weighted_fderiv_integrable F K hF a b c z k k
  have h₂:=transport_ray_weighted_integrable F K hF A hb a b c z k
  have he:(fun p=>X p • transportRayError F v (T p) z k)=(fun p=>X p • fderiv ℝ F (z • T p) (if k then (0,1) else (1,0))+
      (if k then v.2 else v.1) • X p • F (z • T p)):=by
    funext p
    cases k <;> simp only [transportRayError,Bool.false_eq_true,if_false,if_true,smul_add,smul_smul] <;> rw [mul_comm (X p)]
  rw [he]
  change Integrable (fun p=>(fun p=>X p • fderiv ℝ F (z • T p) (if k then (0,1) else (1,0))) p+
      ((if k then v.2 else v.1) • (fun p=>X p • F (z • T p))) p) transportNormalProd
  exact h₁.add (h₂.smul (if k then v.2 else v.1))

theorem transportFinite_integral (H:ι→ℝ×ℝ→ℂ) (v:ι→ℝ×ℝ) (f:ℝ×ℝ→ℂ)
    (K:ι→NNReal) (h:∀ i,LipschitzWith (K i) (H i))
    (A:ι→ℝ) (hb:∀ i p,‖H i p‖≤A i) (a b c z:ℝ):
    let T:=transportTriangular a b c
    (∫ p,transportFiniteObservable H v f (z • T p) ∂transportNormalProd)=
     ∑ i,(∫ p,H i (z • T p) ∂transportNormalProd)*f (v i):=by
  dsimp only
  unfold transportFiniteObservable
  rw [integral_finsetSum _ (fun i _=>(transport_ray_value_integrable (H i) (K i) (h i) (A i) (hb i) a b c z).mul_const (f (v i)))]
  simp only [integral_mul_const]

theorem transportFinite_error_integral (H:ι→ℝ×ℝ→ℂ) (v:ι→ℝ×ℝ) (f:ℝ×ℝ→ℂ)
    (K:ι→NNReal) (h:∀ i,LipschitzWith (K i) (H i))
    (A:ι→ℝ) (hb:∀ i p,‖H i p‖≤A i) (a b c z:ℝ) (ha:a≠0) (hc:c≠0) (hz:z≠0) (k:Bool):
    let T:=transportTriangular a b c
    (∫ p,transportFiniteError H v f (z • T p) k ∂transportNormalProd)=
     ∑ i,(∫ p,transportRayError (H i) (v i) (T p) z k ∂transportNormalProd)*f (v i):=by
  dsimp only
  rw [integral_congr_ae (transportFinite_error_ae H v f K h a b c z ha hc hz k)]
  rw [integral_finsetSum _ (fun i _=>(transport_ray_error_integrable (H i) (K i) (h i) (A i) (hb i) a b c z (v i) k).mul_const (f (v i)))]
  simp only [integral_mul_const]

theorem transportFinite_weighted_error_integral (H:ι→ℝ×ℝ→ℂ) (v:ι→ℝ×ℝ) (f:ℝ×ℝ→ℂ)
    (K:ι→NNReal) (h:∀ i,LipschitzWith (K i) (H i))
    (A:ι→ℝ) (hb:∀ i p,‖H i p‖≤A i) (a b c z:ℝ) (ha:a≠0) (hc:c≠0) (hz:z≠0) (k:Bool):
    let T:=transportTriangular a b c
    let X:=fun p=>if k then (T p).2 else (T p).1
    (∫ p,X p • transportFiniteError H v f (z • T p) k ∂transportNormalProd)=
     ∑ i,(∫ p,X p • transportRayError (H i) (v i) (T p) z k ∂transportNormalProd)*f (v i):=by
  dsimp only
  let T:=transportTriangular a b c
  let X:=fun p=>if k then (T p).2 else (T p).1
  have he:(fun p=>X p • transportFiniteError H v f (z • T p) k)=ᵐ[transportNormalProd]
      (fun p=>∑ i,(X p • transportRayError (H i) (v i) (T p) z k)*f (v i)):=by
    filter_upwards [transportFinite_error_ae H v f K h a b c z ha hc hz k] with p hp
    rw [hp,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Complex.real_smul,mul_assoc,T]
  rw [integral_congr_ae he]
  rw [integral_finsetSum _ (fun i _=>(transport_ray_error_weighted_integrable (H i) (K i) (h i) (A i) (hb i) a b c z (v i) k).mul_const (f (v i)))]
  simp only [integral_mul_const]
end
end YangEvenCuts
