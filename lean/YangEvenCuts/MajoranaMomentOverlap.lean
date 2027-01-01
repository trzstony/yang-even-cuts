import YangEvenCuts.MajoranaProjector

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

theorem majoranaMoment_term (x y:Reused.Fk (Fin d)) (hx:IsEvenFock x) (hy:IsEvenFock y) (S:Finset (Fin (d+d))) :
    (majoranaMoment x S:ℂ)*(majoranaMoment y S:ℂ)=
      star (⟪x,majoranaMonomial S x⟫_ℂ)*⟪y,majoranaMonomial S y⟫_ℂ := by
  nth_rw 1 [← Complex.conj_ofReal (majoranaMoment x S)]
  change star ((majoranaMoment x S:ℝ):ℂ)*((majoranaMoment y S:ℝ):ℂ)=_
  rw [majoranaMoment_ofReal x hx,majoranaMoment_ofReal y hy,majoranaMomentC,majoranaMomentC,star_mul,star_pow,
    show star Complex.I=-Complex.I from Complex.conj_I]
  have he:(-Complex.I)^(S.card/2)*Complex.I^(S.card/2)=1:=by
    rw [← mul_pow,neg_mul,Complex.I_mul_I,neg_neg,one_pow]
  calc
    _ = ((-Complex.I)^(S.card/2)*Complex.I^(S.card/2))*
      (star ⟪x,majoranaMonomial S x⟫_ℂ*⟪y,majoranaMonomial S y⟫_ℂ):=by ring
    _ = _ :=by rw [he,one_mul]

theorem majorana_moment_overlap (x y:Reused.Fk (Fin d)) (hx:IsEvenFock x) (hy:IsEvenFock y) :
    ‖⟪x,y⟫_ℂ‖^2=((2:ℝ)^d)⁻¹*(∑ S:Finset (Fin (d+d)),majoranaMoment x S*majoranaMoment y S) := by
  apply Complex.ofReal_injective
  push_cast
  rw [majoranaProjector_overlap]
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  exact (majoranaMoment_term x y hx hy S).symm

theorem majoranaMomentFock_normSq (x:Reused.Fk (Fin d)) (hx:IsEvenFock x) (hu:‖x‖=1) :
    ‖majoranaMomentFock x‖^2=(2:ℝ)^d := by
  have he:=majorana_moment_overlap x x hx hx
  rw [inner_self_eq_norm_sq_to_K,hu] at he
  norm_num at he
  rw [EuclideanSpace.norm_sq_eq]
  have h:∀ S:Finset (Fin (d+d)),‖majoranaMomentFock x S‖^2=majoranaMoment x S^2:=by
    intro S
    change ‖(majoranaMoment x S:ℂ)‖^2=_
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp only [h]
  simp only [← pow_two] at he
  field_simp at he
  exact he.symm

end
end YangEvenCuts
