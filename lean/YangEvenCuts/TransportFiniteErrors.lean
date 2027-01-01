import YangEvenCuts.TransportRayError
import YangEvenCuts.TransportSteinProduct
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators
set_option maxHeartbeats 600000
section
variable {ι:Type*} [Fintype ι]
noncomputable def transportFiniteObservable (H:ι→ℝ×ℝ→ℂ) (v:ι→ℝ×ℝ) (f:ℝ×ℝ→ℂ) (X:ℝ×ℝ):ℂ:=
  ∑ i,H i X*f (v i)

noncomputable def transportFiniteError (H:ι→ℝ×ℝ→ℂ) (v:ι→ℝ×ℝ) (f:ℝ×ℝ→ℂ) (X:ℝ×ℝ) (k:Bool):ℂ:=
  (if k then deriv (fun y=>transportFiniteObservable H v f (X.1,y)) X.2
    else deriv (fun x=>transportFiniteObservable H v f (x,X.2)) X.1)+
    transportFiniteObservable H v (fun u=>(if k then (u.2:ℂ) else (u.1:ℂ))*f u) X

theorem transportFiniteObservable_deriv_first (H:ι→ℝ×ℝ→ℂ) (v:ι→ℝ×ℝ) (f:ℝ×ℝ→ℂ)
    (X:ℝ×ℝ) (h:∀ i,DifferentiableAt ℝ (H i) X):
    deriv (fun x=>transportFiniteObservable H v f (x,X.2)) X.1=
      ∑ i,fderiv ℝ (H i) X (1,0)*f (v i):=by
  unfold transportFiniteObservable
  have hh (i:ι):HasDerivAt (fun x:ℝ=>H i (x,X.2)) (fderiv ℝ (H i) X (1,0)) X.1:=
    (h i).hasFDerivAt.comp_hasDerivAt X.1 ((hasDerivAt_id X.1).prodMk (hasDerivAt_const X.1 X.2))
  exact (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>(hh i).mul_const (f (v i)))).deriv

theorem transportFiniteObservable_deriv_second (H:ι→ℝ×ℝ→ℂ) (v:ι→ℝ×ℝ) (f:ℝ×ℝ→ℂ)
    (X:ℝ×ℝ) (h:∀ i,DifferentiableAt ℝ (H i) X):
    deriv (fun y=>transportFiniteObservable H v f (X.1,y)) X.2=
      ∑ i,fderiv ℝ (H i) X (0,1)*f (v i):=by
  unfold transportFiniteObservable
  have hh (i:ι):HasDerivAt (fun y:ℝ=>H i (X.1,y)) (fderiv ℝ (H i) X (0,1)) X.2:=
    (h i).hasFDerivAt.comp_hasDerivAt X.2 ((hasDerivAt_const X.2 X.1).prodMk (hasDerivAt_id X.2))
  exact (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>(hh i).mul_const (f (v i)))).deriv

theorem transportFiniteError_sum (H:ι→ℝ×ℝ→ℂ) (v:ι→ℝ×ℝ) (f:ℝ×ℝ→ℂ)
    (X:ℝ×ℝ) (z:ℝ) (k:Bool) (h:∀ i,DifferentiableAt ℝ (H i) (z • X)):
    transportFiniteError H v f (z • X) k=∑ i,transportRayError (H i) (v i) X z k*f (v i):=by
  cases k
  · unfold transportFiniteError
    simp only [Bool.false_eq_true,if_false]
    rw [transportFiniteObservable_deriv_first H v f _ h]
    unfold transportFiniteObservable transportRayError
    simp only [Bool.false_eq_true,if_false,Complex.real_smul,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  · unfold transportFiniteError
    simp only [if_true]
    rw [transportFiniteObservable_deriv_second H v f _ h]
    unfold transportFiniteObservable transportRayError
    simp only [if_true,Complex.real_smul,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring

theorem transportFinite_ae_diff (H:ι→ℝ×ℝ→ℂ) (K:ι→NNReal) (h:∀ i,LipschitzWith (K i) (H i))
    (a b c z:ℝ) (ha:a≠0) (hc:c≠0) (hz:z≠0):
    ∀ᵐ p ∂transportNormalProd,∀ i,DifferentiableAt ℝ (H i) (z • transportTriangular a b c p):=by
  rw [ae_all_iff]
  intro i
  simp only [transportTriangular_scale]
  exact transportTriangular_ae_diff (H i) (K i) (h i) (z*a) (z*b) (z*c) (mul_ne_zero hz ha) (mul_ne_zero hz hc)

theorem transportFinite_error_ae (H:ι→ℝ×ℝ→ℂ) (v:ι→ℝ×ℝ) (f:ℝ×ℝ→ℂ)
    (K:ι→NNReal) (h:∀ i,LipschitzWith (K i) (H i))
    (a b c z:ℝ) (ha:a≠0) (hc:c≠0) (hz:z≠0) (k:Bool):
    ∀ᵐ p ∂transportNormalProd,transportFiniteError H v f (z • transportTriangular a b c p) k=
      ∑ i,transportRayError (H i) (v i) (transportTriangular a b c p) z k*f (v i):=by
  filter_upwards [transportFinite_ae_diff H K h a b c z ha hc hz] with p hp
  exact transportFiniteError_sum H v f _ z k hp
end
end YangEvenCuts
