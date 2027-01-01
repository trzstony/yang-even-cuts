import YangEvenCuts.MajoranaCompression

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

noncomputable def historyTargetCoeff (f:ℕ→Reused.Fk (Fin d)) : (m:ℕ)→MixHistory d m→ℂ
  | 0,_=>1
  | m+1,h=>historyTargetCoeff f m h.1*star (f (m+1) h.2)

noncomputable def historyCompressed (f:ℕ→Reused.Fk (Fin d)) (θ:ℕ→ℝ) : ℕ→Reused.Fk (Fin d)
  | 0=>f 0
  | m+1=>majoranaCompression (f (m+1)) (θ m) (historyCompressed f θ m)

theorem historyCompressed_sum (f:ℕ→Reused.Fk (Fin d)) (θ:ℕ→ℝ) (m:ℕ) :
    historyCompressed f θ m=∑ h:MixHistory d m,historyTargetCoeff f m h • historyInput f θ m h := by
  induction m with
  | zero =>
    change f 0=∑ _h:Unit,(1:ℂ) • f 0
    simp
  | succ m ih =>
    change majoranaCompression (f (m+1)) (θ m) (historyCompressed f θ m)=
      ∑ h:MixHistory d m × Finset (Fin d),(historyTargetCoeff f m h.1*star (f (m+1) h.2)) •
        firstOutputSlice (majoranaRotation d (θ m) (blockTensor (historyInput f θ m h.1) (f (m+1)))) h.2
    rw [ih,map_sum,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro h _
    rw [map_smul,majoranaCompression_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro T _
    rw [smul_smul]

theorem historyTargetCoeff_norm (f:ℕ→Reused.Fk (Fin d)) (hf:∀ m,‖f m‖=1) (m:ℕ) :
    (∑ h:MixHistory d m,‖historyTargetCoeff f m h‖^2)=1 := by
  induction m with
  | zero =>
    change (∑ _h:Unit,‖(1:ℂ)‖^2)=1
    simp
  | succ m ih =>
    change (∑ h:MixHistory d m × Finset (Fin d),‖historyTargetCoeff f m h.1*star (f (m+1) h.2)‖^2)=1
    rw [Fintype.sum_prod_type]
    simp only [norm_mul,norm_star,mul_pow,← Finset.mul_sum]
    rw [← EuclideanSpace.norm_sq_eq,hf,one_pow]
    simp only [mul_one]
    exact ih

theorem historyCompressed_probability (g:Reused.Fk (Fin d)) (f:ℕ→Reused.Fk (Fin d)) (hf:∀ m,‖f m‖=1) (θ:ℕ→ℝ) (m:ℕ) :
    ‖⟪g,historyCompressed f θ m⟫_ℂ‖^2≤historyProbability g f θ m := by
  rw [historyCompressed_sum,inner_sum]
  simp only [inner_smul_right]
  have hs:=norm_sum_le (Finset.univ:Finset (MixHistory d m))
    (fun h=>historyTargetCoeff f m h*⟪g,historyInput f θ m h⟫_ℂ)
  apply (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans
  simp only [norm_mul]
  have hc:=Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) Finset.univ
    (fun h:MixHistory d m=>‖historyTargetCoeff f m h‖)
    (fun h=>‖⟪g,historyInput f θ m h⟫_ℂ‖)
  rw [historyTargetCoeff_norm f hf,one_mul] at hc
  exact hc

theorem historyCompressed_const (y:Reused.Fk (Fin d)) (θ:ℝ) (m:ℕ) :
    historyCompressed (fun _=>y) (fun _=>θ) m=(majoranaCompression y θ ^m) y := by
  induction m with
  | zero => simp [historyCompressed]
  | succ m ih => rw [historyCompressed,ih,pow_succ',mul_apply_eq_comp]

end
end YangEvenCuts
