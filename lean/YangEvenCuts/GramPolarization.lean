import YangEvenCuts.GramFourthError

/-! Complex polarization of the centered operator Gram errors. -/
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def centeredCross (A B:EndOp E) (x:E) : E :=
  star A (B x) - (Inner.inner ℂ (A x) (B x)) • x

noncomputable def centeredQuad (A:EndOp E) (x:E) : E := centeredCross A A x

theorem centeredCross_polarize (A B:EndOp E) (x:E) :
    (4:ℂ) • centeredCross A B x =
      centeredQuad (A+B) x-centeredQuad (A-B) x -
      Complex.I • (centeredQuad (A+Complex.I • B) x-centeredQuad (A-Complex.I • B) x) := by
  unfold centeredQuad centeredCross
  simp only [star_add,star_sub,star_smul,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    map_add,map_sub,map_smul,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    inner_smul_left,inner_smul_right,Complex.star_def,Complex.conj_I,smul_add,smul_sub,smul_smul]
  match_scalars <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring

theorem centeredCross_bound (A B:EndOp E) (x:E) (ε:ℝ)
    (h₁:‖centeredQuad (A+B) x‖≤ε)
    (h₂:‖centeredQuad (A-B) x‖≤ε)
    (h₃:‖centeredQuad (A+Complex.I • B) x‖≤ε)
    (h₄:‖centeredQuad (A-Complex.I • B) x‖≤ε) :
    ‖centeredCross A B x‖≤ε := by
  have h := congrArg norm (centeredCross_polarize A B x)
  rw [norm_smul,show ‖(4:ℂ)‖=4 by norm_num] at h
  have hh := norm_sub_le (centeredQuad (A+B) x-centeredQuad (A-B) x)
    (Complex.I • (centeredQuad (A+Complex.I • B) x-centeredQuad (A-Complex.I • B) x))
  rw [← h,norm_smul,Complex.norm_I,one_mul] at hh
  have h12 := norm_sub_le (centeredQuad (A+B) x) (centeredQuad (A-B) x)
  have h34 := norm_sub_le (centeredQuad (A+Complex.I • B) x) (centeredQuad (A-Complex.I • B) x)
  linarith

end
end YangEvenCuts
