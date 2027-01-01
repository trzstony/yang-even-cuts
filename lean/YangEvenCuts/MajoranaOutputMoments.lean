import YangEvenCuts.MajoranaParityExpansion

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

theorem blockTensor_parity (x y:Reused.Fk (Fin d)) (n m:ℕ)
    (hx:HasFockParity x n) (hy:HasFockParity y m) : HasFockParity (blockTensor x y) (n+m) := by
  rw [fockParity_eigen_coord] at hx hy ⊢
  intro U
  rw [← blockUnion_split U,blockUnion_card,blockTensor_apply,pow_add,pow_add]
  calc
    _ = ((-1:ℂ)^(blockLeft U).card*x (blockLeft U))*((-1:ℂ)^(blockRight U).card*y (blockRight U)):=by ring
    _ = _:=by rw [hx,hy]; ring

theorem firstOutputMomentC_sum (z:Reused.Fk (Fin (d+d))) (S:Finset (Fin (d+d))) :
    (∑ T:Finset (Fin d),majoranaMomentC (firstOutputSlice z T) S)=
      Complex.I^(S.card/2)*⟪z,majoranaLeftWord (S.sort (·≤·)) z⟫_ℂ := by
  rw [firstOutputSlice_inner_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  rw [firstOutputSlice_word,majoranaMomentC]
  rfl

theorem majoranaMixed_eigen_moment_term (a b:ℝ) (x y:Reused.Fk (Fin d)) (n m:ℕ)
    (hx:HasFockParity x n) (hy:HasFockParity y m) (S I J:Finset (Fin (d+d)))
    (hd:Disjoint I J) (hS:I∪J=S) :
    Complex.I^(S.card/2)*⟪blockTensor x y,mixedActionTerm (a:ℂ) ((b:ℂ)*(-1:ℂ)^n) x y I J⟫_ℂ =
      shuffleSign I J*((a:ℂ)^I.card*(majoranaMoment x I:ℂ))*((b:ℂ)^J.card*(majoranaMoment y J:ℂ)) := by
  unfold mixedActionTerm
  rw [inner_smul_right,blockTensor_inner',HasFockParity.moment_ofReal x n hx,HasFockParity.moment_ofReal y m hy,
    majoranaMomentC,majoranaMomentC]
  by_cases hi:Even I.card
  · by_cases hj:Even J.card
    · have he:S.card=I.card+J.card:=by rw [← hS,Finset.card_union_of_disjoint hd]
      have hpow:S.card/2=I.card/2+J.card/2:=by obtain ⟨r,hr⟩:=hi; obtain ⟨s,hs⟩:=hj; omega
      have hp:((-1:ℂ)^n)^J.card=1:=by rw [← pow_mul,mul_comm n J.card,pow_mul,hj.neg_one_pow,one_pow]
      rw [mul_pow,hp,mul_one,hpow,pow_add]
      ring
    · rw [HasFockParity.odd_moment_zero y m hy J (Nat.not_even_iff_odd.mp hj)]
      ring
  · rw [HasFockParity.odd_moment_zero x n hx I (Nat.not_even_iff_odd.mp hi)]
    ring

theorem majoranaOutputMomentVector (x y:Reused.Fk (Fin d)) (n m:ℕ)
    (hx:HasFockParity x n) (hy:HasFockParity y m) (θ:ℝ) :
    (∑ T:Finset (Fin d),majoranaMomentFock (firstOutputSlice (majoranaRotation d θ (blockTensor x y)) T))=
      wedgeFock (fockD (fun _=>Real.cos θ) (majoranaMomentFock x)) (fockD (fun _=>Real.sin θ) (majoranaMomentFock y)) := by
  let A:=majoranaRotation d θ
  let X:=blockTensor x y
  have hpar:HasFockParity (A X) (n+m):=majoranaRotation_preserves_parity θ X (n+m) (blockTensor_parity x y n m hx hy)
  ext S
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  change (∑ T:Finset (Fin d),(majoranaMoment (firstOutputSlice (A X) T) S:ℂ))=_
  simp only [HasFockParity.moment_ofReal _ _ (firstOutputSlice_parity _ _ hpar _)]
  rw [firstOutputMomentC_sum]
  have he:⟪A X,majoranaLeftWord (S.sort (·≤·)) (A X)⟫_ℂ=
      ⟪X,majoranaMixedWord (Real.cos θ:ℂ) (Real.sin θ:ℂ) (S.sort (·≤·)) X⟫_ℂ:=by
    calc
      _ = ⟪X,star A (majoranaLeftWord (S.sort (·≤·)) (A X))⟫_ℂ:=by rw [LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
      _ = ⟪X,(star A*majoranaLeftWord (S.sort (·≤·))*A) X⟫_ℂ:=by rw [mul_apply_eq_comp,mul_apply_eq_comp]
      _ = _:=by rw [show star A*majoranaLeftWord (S.sort (·≤·))*A=_ from majoranaRotation_word_pullback θ _]
  rw [he,majoranaMixedWord_action_eigen _ _ x y n hx,wedgeFock_powerset,inner_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  have hs:=Finset.mem_powerset.mp hI
  rw [fockD_apply,fockD_apply,fockWeight_const,fockWeight_const]
  exact majoranaMixed_eigen_moment_term (Real.cos θ) (Real.sin θ) x y n m hx hy S I (S\I)
    Finset.disjoint_sdiff (Finset.union_sdiff_of_subset hs)

end
end YangEvenCuts
