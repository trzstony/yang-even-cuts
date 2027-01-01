import YangEvenCuts.TwoCopyRotationAlgebra

namespace YangEvenCuts
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def localDilation (C:EndOp E) (g:ℝ) : EndOp E :=
  1+((g-1:ℝ):ℂ) • (C*star C)+((g⁻¹-1:ℝ):ℂ) • (star C*C)

theorem localDilation_factorization (C:EndOp E) (hC:C*C=0) (htr:C*star C*C=C)
    (u v:ℝ) (hu:0<u) (hv:0<v) :
    (1-(u:ℂ) • star C)*(1+(((u+v)⁻¹:ℝ):ℂ) • C) =
      localRotation C u*(1+(dilationXi u v:ℂ) • C)*localDilation C (dilationG u) := by
  let U := star C
  let P := C*U
  let Q := U*C
  let g := dilationG u
  let a : ℂ := ((g⁻¹-1:ℝ):ℂ)
  let b : ℂ := ((u/g:ℝ):ℂ)
  let d : ℂ := ((g-1:ℝ):ℂ)
  let e : ℂ := ((dilationXi u v:ℝ):ℂ)
  have hU : U*U=0 := by
    have h := congrArg star hC
    simpa only [U,star_mul,star_zero] using h
  have hUt : U*C*U=U := by
    have h := congrArg star htr
    simpa only [U,star_mul,star_star,mul_assoc] using h
  have hPP : P*P=P := by unfold P; rw [← mul_assoc,htr]
  have hQQ : Q*Q=Q := by unfold Q; rw [← mul_assoc,hUt]
  have hPQ : P*Q=0 := by unfold P Q; rw [show C*U*(U*C)=C*(U*U)*C by noncomm_ring,hU]; simp
  have hQP : Q*P=0 := by unfold P Q; rw [show U*C*(C*U)=U*(C*C)*U by noncomm_ring,hC]; simp
  have hPC : P*C=C := htr
  have hQC : Q*C=0 := by unfold Q; rw [mul_assoc,hC,mul_zero]
  have hCP : C*P=0 := by unfold P; rw [← mul_assoc,hC,zero_mul]
  have hCQ : C*Q=C := by unfold Q; rw [← mul_assoc,htr]
  have hPU : P*U=0 := by unfold P; rw [mul_assoc,hU,mul_zero]
  have hQU : Q*U=U := hUt
  have hUP : U*P=U := by unfold P; rw [← mul_assoc,hUt]
  have hUQ : U*Q=0 := by unfold Q; rw [← mul_assoc,hU,zero_mul]
  have hD : localDilation C g=1+d • P+a • Q := rfl
  have hO : localRotation C u=1+a • (P+Q)+b • (C-U) := rfl
  have hmid : (1+e • C)*localDilation C g=1+d • P+a • Q+(e*(1+a)) • C := by
    rw [hD]
    simp only [add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,smul_smul,hCP,hCQ,smul_zero,add_zero]
    module
  have hleft : (1-(u:ℂ) • U)*(1+(((u+v)⁻¹:ℝ):ℂ) • C)=
      1+(((u+v)⁻¹:ℝ):ℂ) • C-(u:ℂ) • U-((u:ℂ)*(((u+v)⁻¹:ℝ):ℂ)) • Q := by
    simp only [sub_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,smul_smul]
    dsimp only [Q]
    module
  change (1-(u:ℂ) • U)*(1+(((u+v)⁻¹:ℝ):ℂ) • C)=
      localRotation C u*(1+e • C)*localDilation C g
  rw [hleft,mul_assoc,hmid,hO]
  have hg : 0<g := dilationG_pos u
  have hgs : g^2=1+u^2 := dilationG_sq u
  have hT : 0<u+v := by positivity
  have hp : a+d+a*d=0 := by
    have h : (g⁻¹-1)+(g-1)+(g⁻¹-1)*(g-1)=0 := by field_simp; ring
    dsimp [a,b,d,e]
    exact_mod_cast h
  have hq : 2*a+a*a-b*e*(1+a)=-(u:ℂ)*(((u+v)⁻¹:ℝ):ℂ) := by
    have h : 2*(g⁻¹-1)+(g⁻¹-1)*(g⁻¹-1)-(u/g)*dilationXi u v*(1+(g⁻¹-1))= -u*(u+v)⁻¹ := by
      unfold dilationXi
      field_simp [hg.ne',hT.ne']
      ring_nf
      rw [hgs]
      ring
    dsimp [a,b,d,e]
    exact_mod_cast h
  have hc : e*(1+a)+a*e*(1+a)+b+b*a=(((u+v)⁻¹:ℝ):ℂ) := by
    have h : dilationXi u v*(1+(g⁻¹-1))+(g⁻¹-1)*dilationXi u v*(1+(g⁻¹-1))+
        u/g+(u/g)*(g⁻¹-1)=(u+v)⁻¹ := by
      unfold dilationXi
      field_simp [hg.ne',hT.ne']
      ring_nf
      rw [hgs]
    dsimp [a,b,d,e]
    exact_mod_cast h
  have hu' : -b-b*d=-(u:ℂ) := by
    have h : -(u/g)-(u/g)*(g-1)= -u := by field_simp; ring
    dsimp [a,b,d,e]
    exact_mod_cast h
  simp only [add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,smul_smul,
    hPP,hQQ,hPQ,hQP,hPC,hQC,hCP,hCQ,hPU,hQU,hUP,hUQ,hC,hU,smul_zero,add_zero,zero_add,sub_zero]
  change _ = _
  -- Collect the four independent matrix blocks and substitute scalar identities.
  calc
    _ = 1+(a+d+a*d) • P+(2*a+a*a-b*e*(1+a)) • Q+
        (e*(1+a)+a*e*(1+a)+b+b*a) • C+(-b-b*d) • U := by
      rw [hp,hq,hc,hu']; simp; module
    _ = _ := by module

end
end YangEvenCuts
