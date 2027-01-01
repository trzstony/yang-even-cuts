import YangEvenCuts.OneBodyScalar
import Mathlib.Analysis.Calculus.MeanValue

namespace YangEvenCuts
open Set

noncomputable def oneBodyLprime (γ w₀ θ:ℝ) : ℝ :=
  2-2*oneBodyW w₀ θ*oneBodyZ γ w₀ θ/(γ*(1-(oneBodyZ γ w₀ θ)^2))

noncomputable def oneBodyLsecond (γ w₀ θ:ℝ) : ℝ :=
  -8*oneBodyW w₀ θ*oneBodyZ γ w₀ θ/(γ*(1-(oneBodyZ γ w₀ θ)^2))+
  4*(oneBodyW w₀ θ)^2*(1+(oneBodyZ γ w₀ θ)^2)/(γ^2*(1-(oneBodyZ γ w₀ θ)^2)^2)

theorem oneBodyW_eq_z (γ w₀ θ:ℝ) (hγ:γ≠0) :
    oneBodyW w₀ θ=1-2*γ*oneBodyZ γ w₀ θ+γ^2 := by
  unfold oneBodyZ
  field_simp
  ring

theorem oneBodyLprime_deriv (γ w₀ θ:ℝ) (hγ:γ≠0) (hz:|oneBodyZ γ w₀ θ|<1) :
    HasDerivAt (oneBodyLprime γ w₀) (oneBodyLsecond γ w₀ θ) θ := by
  have hz' : 1-(oneBodyZ γ w₀ θ)^2≠0 := by
    have hh:=abs_lt.mp hz
    nlinarith [mul_pos (show 0<1+oneBodyZ γ w₀ θ by linarith) (show 0<1-oneBodyZ γ w₀ θ by linarith)]
  have hnum := ((oneBodyW_deriv w₀ θ).const_mul 2).mul (oneBodyZ_deriv γ w₀ θ)
  have hden := (((oneBodyZ_deriv γ w₀ θ).pow 2).const_sub 1).const_mul γ
  have hD := (hnum.div hden (mul_ne_zero hγ hz')).const_sub 2
  convert hD using 1
  · funext t
    rfl
  · unfold oneBodyLsecond
    simp only [Pi.pow_apply,Pi.mul_apply,Nat.reduceSub,pow_one]
    field_simp [hγ,hz']
    ring

theorem oneBodyLsecond_bound (γ w₀ θ:ℝ) (hγ0:0<γ) (hγ1:γ≤1)
    (hz0:0≤oneBodyZ γ w₀ θ) (hzγ:oneBodyZ γ w₀ θ≤γ) (hz1:oneBodyZ γ w₀ θ<1) :
    oneBodyLsecond γ w₀ θ≤32/γ^2 := by
  unfold oneBodyLsecond
  rw [oneBodyW_eq_z γ w₀ θ hγ0.ne']
  exact oneBody_second_bound γ _ hγ0 hγ1 hz0 hzγ hz1

/-- Quadratic Taylor upper bound throughout a valid one-coordinate interval. -/
theorem oneBodyTaylor_upper (γ w₀ θ:ℝ) (hγ0:0<γ) (hγ1:γ≤1) (hw₀:0<w₀)
    (hz:∀ t∈Set.uIcc 0 θ,0≤oneBodyZ γ w₀ t ∧ oneBodyZ γ w₀ t≤γ ∧ oneBodyZ γ w₀ t<1) :
    oneBodyL γ w₀ θ≤oneBodyL γ w₀ 0+oneBodyLprime γ w₀ 0*θ+16/γ^2*θ^2 := by
  let F:=fun t:ℝ=>oneBodyL γ w₀ 0+oneBodyLprime γ w₀ 0*t+16/γ^2*t^2-oneBodyL γ w₀ t
  let F' := fun t:ℝ=> oneBodyLprime γ w₀ 0+32/γ^2*t-oneBodyLprime γ w₀ t
  have hF (t:ℝ) (ht:t∈Set.uIcc 0 θ) : HasDerivAt F (F' t) t := by
    have hz' := hz t ht
    have hza : |oneBodyZ γ w₀ t|<1 := by rw [abs_of_nonneg hz'.1]; exact hz'.2.2
    have h₁ := ((hasDerivAt_id t).const_mul (oneBodyLprime γ w₀ 0)).const_add (oneBodyL γ w₀ 0)
    have h₂ := ((hasDerivAt_id t).pow 2).const_mul (16/γ^2)
    have h₃ := oneBodyL_deriv γ w₀ t hγ0.ne' hw₀ hza
    convert (h₁.add h₂).sub h₃ using 1
    · funext s
      rfl
    · unfold F' oneBodyLprime
      simp only [id_eq]
      ring
  have hF' (t:ℝ) (ht:t∈Set.uIcc 0 θ) : HasDerivAt F' (32/γ^2-oneBodyLsecond γ w₀ t) t := by
    have hz' := hz t ht
    have hza : |oneBodyZ γ w₀ t|<1 := by rw [abs_of_nonneg hz'.1]; exact hz'.2.2
    have h₁ := ((hasDerivAt_id t).const_mul (32/γ^2)).const_add (oneBodyLprime γ w₀ 0)
    convert h₁.sub (oneBodyLprime_deriv γ w₀ t hγ0.ne' hza) using 1
    · funext s
      rfl
    · ring
  have hmono : MonotoneOn F' (Set.uIcc 0 θ) := by
    apply monotoneOn_of_deriv_nonneg (convex_uIcc _ _)
    · exact fun t ht=>(hF' t ht).continuousAt.continuousWithinAt
    · intro t ht
      have ht' := interior_subset ht
      exact (hF' t ht').differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hF' t ht').deriv]
      exact sub_nonneg.mpr (oneBodyLsecond_bound γ w₀ t hγ0 hγ1 (hz t ht').1 (hz t ht').2.1 (hz t ht').2.2)
  have hzero:F' 0=0:=by unfold F'; ring
  have hFzero:F 0=0:=by unfold F; ring
  by_cases ht:0≤θ
  · have hu:Set.uIcc 0 θ=Set.Icc 0 θ:=Set.uIcc_of_le ht
    have hm : MonotoneOn F (Set.Icc 0 θ) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro t hh; exact (hF t (hu.symm ▸ hh)).continuousAt.continuousWithinAt
      · intro t hh; exact (hF t (hu.symm ▸ interior_subset hh)).differentiableAt.differentiableWithinAt
      · intro t hh
        have hh':t∈Set.Icc 0 θ:=interior_subset hh
        rw [(hF t (hu.symm ▸ hh')).deriv,← hzero]
        exact hmono (hu.symm ▸ left_mem_Icc.mpr ht) (hu.symm ▸ hh') hh'.1
    have H := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    rw [hFzero] at H
    exact sub_nonneg.mp H
  · have ht':θ≤0:=le_of_not_ge ht
    have hu:Set.uIcc 0 θ=Set.Icc θ 0:=Set.uIcc_of_ge ht'
    have hm : AntitoneOn F (Set.Icc θ 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · intro t hh; exact (hF t (hu.symm ▸ hh)).continuousAt.continuousWithinAt
      · intro t hh; exact (hF t (hu.symm ▸ interior_subset hh)).differentiableAt.differentiableWithinAt
      · intro t hh
        have hh':t∈Set.Icc θ 0:=interior_subset hh
        rw [(hF t (hu.symm ▸ hh')).deriv,← hzero]
        exact hmono (hu.symm ▸ hh') (hu.symm ▸ right_mem_Icc.mpr ht') hh'.2
    have H := hm (left_mem_Icc.mpr ht') (right_mem_Icc.mpr ht') ht'
    rw [hFzero] at H
    exact sub_nonneg.mp H

end YangEvenCuts
