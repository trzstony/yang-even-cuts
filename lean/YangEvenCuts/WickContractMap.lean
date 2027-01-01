import YangEvenCuts.WickContractOptimize
import YangEvenCuts.WickPeak

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d k:ℕ}

noncomputable def wickConj (x:HilbertForm d k) : HilbertForm d k :=
  WithLp.toLp 2 (fun i=>star (x i))

theorem wickConj_involutive (x:HilbertForm d k) : wickConj (wickConj x)=x:=by
  ext i
  change star (star (x i))=x i
  exact star_star _

theorem wickConj_norm (x:HilbertForm d k) : ‖wickConj x‖=‖x‖:=by
  have h:‖wickConj x‖^2=‖x‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun t:ℝ=>t^2) (norm_star (x i))
  nlinarith [norm_nonneg (wickConj x),norm_nonneg x]

theorem wickConj_inner (x y:HilbertForm d k) :
  Inner.inner ℂ (wickConj x) (wickConj y)=star (Inner.inner ℂ x y):=by
  rw [PiLp.inner_apply,PiLp.inner_apply,star_sum]
  apply Finset.sum_congr rfl
  intro i _
  change star (y i)*star (star (x i))=star (y i*star (x i))
  rw [star_mul,star_star]
  ring

noncomputable def wickContractMap (v:Form d (2+k)) : HilbertForm d 2→ₗ[ℂ] HilbertForm d k where
  toFun z:=WithLp.toLp 2 (fun I=>∑ t:DetIndex d 2,z t*cutCoeff v t I)
  map_add' x y:=by
    ext I
    change (∑ t,(x t+y t)*cutCoeff v t I)=_
    simp [add_mul,Finset.sum_add_distrib]
  map_smul' c z:=by
    ext I
    change (∑ t,(c*z t)*cutCoeff v t I)=_
    simp [mul_assoc,Finset.mul_sum]

theorem wickContractMap_conj (v:Form d (2+k)) (z:HilbertForm d 2) :
    WithLp.ofLp (wickContractMap v (wickConj z))=contraction (cutCoeff v) (WithLp.ofLp z):=rfl

theorem wickContractMap_basis (v:Form d (2+k)) (I:DetIndex d 2) :
    WithLp.ofLp (wickContractMap v (EuclideanSpace.basisFun (DetIndex d 2) ℂ I))=partialContract v I:=by
  funext K
  change (∑ t,(EuclideanSpace.basisFun (DetIndex d 2) ℂ I) t*cutCoeff v t K)=cutCoeff v I K
  rw [EuclideanSpace.basisFun_apply]
  simp [EuclideanSpace.single,PiLp.single_apply,Finset.sum_ite_eq]

theorem wickContractMap_trace (v:Form d (2+k)) :
    (∑ I:DetIndex d 2,‖wickContractMap v (EuclideanSpace.basisFun (DetIndex d 2) ℂ I)‖^2)=
      ((2+k).choose 2:ℝ)*‖gradeEmbed v‖^2 := by
  rw [gradeEmbed_norm,←contraction_list_identity]
  apply Finset.sum_congr rfl
  intro I _
  rw [←wickContractMap_basis]
  change ‖wickContractMap v (EuclideanSpace.basisFun (DetIndex d 2) ℂ I)‖^2=_
  exact EuclideanSpace.norm_sq_eq _

end
end YangEvenCuts
