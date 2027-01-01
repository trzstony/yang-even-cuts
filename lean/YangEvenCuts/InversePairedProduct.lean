import YangEvenCuts.InverseMode
import YangEvenCuts.InverseOrbitParity
import YangEvenCuts.WickOrderedAdjoint
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {n:ℕ}

noncomputable def inversePairedCoeff (p:Fin n→ℝ) (I:Finset (Fin n)):ℝ:=
  (∏ i∈I,Real.sqrt (p i))*(∏ i∈Iᶜ,Real.sqrt (1-p i))

noncomputable def inversePairedProduct (p:Fin n→ℝ):PlaneFock n:=
  ∑ I:Finset (Fin n),(inversePairedCoeff p I:ℂ) • fockDelta (pairCoords I)

theorem inversePairedProduct_at (p:Fin n→ℝ) (I:Finset (Fin n)):
    inversePairedProduct p (pairCoords I)=(inversePairedCoeff p I:ℂ):=by
  classical
  unfold inversePairedProduct
  rw [WithLp.ofLp_sum,Finset.sum_apply,Finset.sum_eq_single I]
  · simp [PiLp.smul_apply,fockDelta_apply]
  · intro J hJ hJI
    simp [PiLp.smul_apply,fockDelta_apply,show pairCoords I≠pairCoords J from fun h=>hJI ((pairCoords_injective n h).symm)]
  · simp

theorem inversePairedProduct_zero (p:Fin n→ℝ) (S:Finset (Fin (2*n))) (hS:∀ I:Finset (Fin n),pairCoords I≠S):
    inversePairedProduct p S=0:=by
  unfold inversePairedProduct
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro I hI
  simp [PiLp.smul_apply,fockDelta_apply,Ne.symm (hS I)]

theorem inversePairedProduct_even (p:Fin n→ℝ):InverseFixedParity 0 (inversePairedProduct p):=by
  intro S hS
  apply inversePairedProduct_zero
  intro I hI
  apply hS
  rw [←hI,pairCoords_card]
  omega

theorem inversePairedCoeff_sq (p:Fin n→ℝ) (hp:∀ i,0 ≤ p i ∧ p i ≤ 1) (I:Finset (Fin n)):
    inversePairedCoeff p I^2=(∏ i∈I,p i)*(∏ i∈Iᶜ,(1-p i)):=by
  unfold inversePairedCoeff
  rw [mul_pow,←Finset.prod_pow,←Finset.prod_pow]
  simp_rw [Real.sq_sqrt (hp _).1,Real.sq_sqrt (sub_nonneg.mpr (hp _).2)]

theorem inversePairedProduct_norm (p:Fin n→ℝ) (hp:∀ i,0 ≤ p i ∧ p i ≤ 1):
    ‖inversePairedProduct p‖=1:=by
  have he:‖inversePairedProduct p‖^2=∑ I:Finset (Fin n), inversePairedCoeff p I^2:=by
    rw [←inner_self_eq_norm_sq (𝕜:=ℂ)]
    conv_lhs=>rw [inversePairedProduct]
    -- inner expansion in the first argument only
    change (⟪(∑ I:Finset (Fin n),(inversePairedCoeff p I:ℂ) • fockDelta (pairCoords I)),inversePairedProduct p⟫_ℂ).re=_
    rw [sum_inner,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro I hI
    rw [inner_smul_left,fockDelta_inner_left,inversePairedProduct_at]
    simp [Complex.mul_re,pow_two]
  have hsum:(∑ I:Finset (Fin n), inversePairedCoeff p I^2)=1:=by
    simp_rw [inversePairedCoeff_sq p hp]
    rw [←Fintype.prod_add]
    simp
  nlinarith [norm_nonneg (inversePairedProduct p),he.trans hsum]

noncomputable def inversePairedInFrame (e:Frame (2*n)) (p:Fin n→ℝ) (ζ:ℂ):PlaneFock n:=
  ζ • frameExteriorMap e (inversePairedProduct p)

theorem inversePairedInFrame_norm (e:Frame (2*n)) (p:Fin n→ℝ) (hp:∀ i,0 ≤ p i ∧ p i ≤ 1) (ζ:ℂ) (hζ:‖ζ‖=1):
    ‖inversePairedInFrame e p ζ‖=1:=by rw [inversePairedInFrame,norm_smul,frameExteriorMap_norm,inversePairedProduct_norm p hp,hζ,mul_one]

end YangEvenCuts
