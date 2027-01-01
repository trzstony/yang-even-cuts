import YangEvenCuts.TwoCopyExchange

namespace YangEvenCuts
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def generalRotation (C:EndOp E) (a b:ℝ) : EndOp E :=
  1+(((a-1:ℝ):ℂ) • (C*star C+star C*C))+((b:ℂ) • (C-star C))

theorem generalRotation_star_mul (C:EndOp E) (hC:C*C=0) (htr:C*star C*C=C) (a₀ b₀:ℝ) (hab:a₀^2+b₀^2=1) :
    star (generalRotation C a₀ b₀)*generalRotation C a₀ b₀=1 := by
  let P := C*star C+star C*C
  let J := C-star C
  let a : ℂ := (a₀-1:ℝ)
  let b : ℂ := b₀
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
    have h : 2*(a₀-1)+(a₀-1)*(a₀-1)+b₀*b₀=0 := by nlinarith
    dsimp [a,b]
    exact_mod_cast h
  have ho : generalRotation C a₀ b₀=1+a • P+b • J := rfl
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

theorem commute_generalRotation (A C:EndOp E) (h₁:Commute A C) (h₂:Commute A (star C)) (a b:ℝ) :
    Commute A (generalRotation C a b) := by
  unfold generalRotation
  exact ((Commute.one_right A).add_right
    (((h₁.mul_right h₂).add_right (h₂.mul_right h₁)).smul_right _)).add_right
      ((h₁.sub_right h₂).smul_right _)

theorem generalRotation_commute (A B:EndOp E)
    (h₁:Commute A B) (h₂:Commute A (star B))
    (h₃:Commute (star A) B) (h₄:Commute (star A) (star B)) (a b c d:ℝ) :
    Commute (generalRotation A a b) (generalRotation B c d) :=
  (commute_generalRotation (generalRotation B c d) A
    (commute_generalRotation A B h₁ h₂ c d).symm
    (commute_generalRotation (star A) B h₃ h₄ c d).symm a b).symm

end
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]

noncomputable def exchangeRotationWeighted (w:ι→ℝ) (s:Finset ι) : CopyOp ι :=
  s.noncommProd (fun i=>generalRotation (copyTransfer i)
    (w i/dilationG (w i)) (dilationG (w i))⁻¹) (by
    intro i hi j hj hij
    apply generalRotation_commute
    · exact copyTransfer_comm i j hij
    · exact copyTransfer_mixed_comm i j hij
    · exact (copyTransfer_mixed_comm j i hij.symm).symm
    · unfold Commute SemiconjBy
      have h := congrArg star (copyTransfer_comm j i hij.symm).eq
      simpa only [star_mul] using h)

theorem exchangeRotationWeighted_norm (w:ι→ℝ) (s:Finset ι) (x:CopyFock ι) :
    ‖exchangeRotationWeighted w s x‖=‖x‖ := by
  apply star_mul_one_norm
  unfold exchangeRotationWeighted
  apply noncommProd_star_mul_one
  intro i hi
  apply generalRotation_star_mul _ (copyTransfer_sq i) (copyTransfer_triple i)
  have hg := dilationG_pos (w i)
  have hs := dilationG_sq (w i)
  field_simp [hg.ne']
  nlinarith

end
end YangEvenCuts
