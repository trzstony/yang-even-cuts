import YangEvenCuts.MajoranaParity

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

noncomputable def majoranaMomentC (x:Reused.Fk (Fin d)) (S:Finset (Fin (d+d))) : ℂ :=
  Complex.I^(S.card/2)*⟪x,majoranaMonomial S x⟫_ℂ

theorem majoranaMoment_real (x:Reused.Fk (Fin d)) (S:Finset (Fin (d+d))) (he:Even S.card) :
    star (majoranaMomentC x S)=majoranaMomentC x S := by
  unfold majoranaMomentC
  rw [star_mul,star_pow,show star Complex.I=-Complex.I from Complex.conj_I]
  have hinner:star (⟪x,majoranaMonomial S x⟫_ℂ)=⟪x,star (majoranaMonomial S) x⟫_ℂ:=by
    change (starRingEnd ℂ) (⟪x,majoranaMonomial S x⟫_ℂ)=_
    rw [inner_conj_symm,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
  rw [hinner,majoranaMonomial_star_even S he,LinearMap.smul_apply,inner_smul_right,neg_pow]
  have hp:(-1:ℂ)^(S.card/2)*(-1:ℂ)^(S.card/2)=1:=by rw [← mul_pow]; norm_num
  calc
    _ = ((-1:ℂ)^(S.card/2)*(-1:ℂ)^(S.card/2))*(Complex.I^(S.card/2)*⟪x,majoranaMonomial S x⟫_ℂ):=by ring
    _ = _ :=by rw [hp,one_mul]

theorem majoranaMoment_odd_zero (x:Reused.Fk (Fin d)) (hx:IsEvenFock x) (S:Finset (Fin (d+d))) (ho:Odd S.card) :
    majoranaMomentC x S=0 := by rw [majoranaMomentC,majorana_odd_moment_zero x hx S ho,mul_zero]

noncomputable def majoranaMoment (x:Reused.Fk (Fin d)) (S:Finset (Fin (d+d))) : ℝ :=
  (majoranaMomentC x S).re

theorem majoranaMoment_ofReal (x:Reused.Fk (Fin d)) (hx:IsEvenFock x) (S:Finset (Fin (d+d))) :
    (majoranaMoment x S:ℂ)=majoranaMomentC x S := by
  by_cases he:Even S.card
  · have hh:=congrArg Complex.im (majoranaMoment_real x S he)
    have hz:(majoranaMomentC x S).im=0:=by
      change -(majoranaMomentC x S).im=(majoranaMomentC x S).im at hh
      linarith
    apply Complex.ext <;> simp [majoranaMoment,hz]
  · rw [majoranaMoment,majoranaMoment_odd_zero x hx S (Nat.not_even_iff_odd.mp he)]
    simp

noncomputable def majoranaMomentFock (x:Reused.Fk (Fin d)) : Reused.Fk (Fin (d+d)) :=
  WithLp.toLp 2 (fun S=>(majoranaMoment x S:ℂ))

theorem majoranaMomentFock_even (x:Reused.Fk (Fin d)) (hx:IsEvenFock x) :
    IsEvenFock (majoranaMomentFock x) := by
  intro S hS
  change (majoranaMoment x S:ℂ)=0
  rw [majoranaMoment_ofReal x hx,majoranaMoment_odd_zero x hx S (Nat.not_even_iff_odd.mp hS)]

noncomputable def majoranaMomentPoly (x:Reused.Fk (Fin d)) (u:ℝ) : ℝ :=
  ∑ S:Finset (Fin (d+d)),majoranaMoment x S^2*u^S.card

theorem majoranaMomentPoly_nonneg (x:Reused.Fk (Fin d)) (u:ℝ) (hu:0≤u) :
    0≤majoranaMomentPoly x u := Finset.sum_nonneg (fun _ _=>mul_nonneg (sq_nonneg _) (pow_nonneg hu _))

end
end YangEvenCuts
