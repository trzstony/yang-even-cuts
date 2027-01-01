import YangEvenCuts.GenericPairCAR
import YangEvenCuts.DilationScalars

/-! Algebra of a nilpotent partial isometry and its adjoint.  This is
the local two-copy empty/double-state rotation with the two single
states fixed; no dimension-specific unitary assumption. -/
namespace YangEvenCuts
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def localRotation (C:EndOp E) (u:ℝ) : EndOp E :=
  let g := dilationG u
  1+(((g⁻¹-1:ℝ):ℂ) • (C*star C+star C*C))+
    (((u/g:ℝ):ℂ) • (C-star C))

theorem localRotation_star_mul (C:EndOp E) (hC:C*C=0) (htr:C*star C*C=C) (u:ℝ) :
    star (localRotation C u)*localRotation C u=1 := by
  let P := C*star C+star C*C
  let J := C-star C
  let a : ℂ := ((dilationG u)⁻¹-1:ℝ)
  let b : ℂ := (u/dilationG u:ℝ)
  have hU : star C*star C=0 := by
    have h := congrArg star hC
    simpa only [star_mul,star_zero] using h
  have hUt : star C*C*star C=star C := by
    have h := congrArg star htr
    simpa only [star_mul,star_star,mul_assoc] using h
  have hP : P*P=P := by
    unfold P
    calc
      _ = C*star C*C*star C+C*(star C*star C)*C+
          star C*(C*C)*star C+star C*C*star C*C := by noncomm_ring
      _ = _ := by rw [htr,hUt,hU,hC]; simp
  have hPJ : P*J=J := by
    unfold P J
    calc
      _ = C*star C*C-C*(star C*star C)+star C*(C*C)-star C*C*star C := by noncomm_ring
      _ = _ := by rw [htr,hUt,hU,hC]; simp
  have hJP : J*P=J := by
    unfold P J
    calc
      _ = (C*C)*star C+C*star C*C-star C*C*star C-(star C*star C)*C := by noncomm_ring
      _ = _ := by rw [htr,hUt,hU,hC]; simp
  have hJJ : J*J=-P := by
    unfold J P
    calc
      _ = C*C-(C*star C+star C*C)+star C*star C := by noncomm_ring
      _ = _ := by rw [hC,hU]; simp
  have hPs : star P=P := by
    unfold P
    simp [star_add,star_mul]
  have hJs : star J=-J := by
    unfold J
    simp [star_sub,sub_eq_add_neg,add_comm]
  have ha : star a=a := by
    dsimp [a]
    exact Complex.conj_ofReal _
  have hb : star b=b := by
    dsimp [b]
    exact Complex.conj_ofReal _
  have hc : 2*a+a*a+b*b=0 := by
    have hg := dilationG_pos u
    have hs := dilationG_sq u
    have h : 2*((dilationG u)⁻¹-1)+((dilationG u)⁻¹-1)^2+(u/dilationG u)^2=0 := by
      field_simp [hg.ne']
      nlinarith only [hs]
    dsimp [a,b]
    exact_mod_cast (show 2*((dilationG u)⁻¹-1)+((dilationG u)⁻¹-1)*((dilationG u)⁻¹-1)+(u/dilationG u)*(u/dilationG u)=0 by simpa [pow_two] using h)
  have ho : localRotation C u=1+a • P+b • J := rfl
  rw [ho,star_add,star_add,star_one,star_smul,star_smul,ha,hb,hPs,hJs]
  simp only [smul_neg]
  calc
    _ = 1 + (2*a) • P + (a*a) • (P*P)+(a*b) • (P*J)-
        (b*a) • (J*P)-(b*b) • (J*J) := by
          simp only [add_mul,mul_add,one_mul,mul_one,sub_mul,mul_sub,neg_mul,
            mul_smul_comm,smul_mul_assoc,smul_smul]
          module
    _ = 1 := by
      rw [hP,hPJ,hJP,hJJ,smul_neg,mul_comm b a]
      have he : (2*a) • P+(a*a) • P+(b*b) • P=0 := by
        rw [← add_smul,← add_smul,hc,zero_smul]
      calc
        _ = 1+((2*a) • P+(a*a) • P+(b*b) • P) := by abel
        _ = 1 := by rw [he,add_zero]

end
end YangEvenCuts
