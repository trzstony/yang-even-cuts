import YangEvenCuts.SubsetNormalizedPower
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {n:ℕ}

theorem subsetQ_scale_power (t:Fin n→ℝ) (j:ℕ):
    subsetQ t j=((Real.sqrt (normSq (twoPower (inversePairForm (fun i=>Real.sqrt (t i))) j)):ℂ)⁻¹) •
      gradeEmbed (twoPower (inversePairForm (fun i=>Real.sqrt (t i))) j):=by
  unfold subsetQ Q
  rw [←gradeEmbed_smul]
  congr 1
  funext I
  simp [normForm]

theorem subsetPair_creation (t:Fin n→ℝ) (ht:∀ i,0≤t i) (j:ℕ)
    (he:0<subsetElem Finset.univ t j) (he':0<subsetElem Finset.univ t (j+1)):
    star (twoFormLower (inversePairForm (fun i=>Real.sqrt (t i)))) (subsetQ t j)=
      ((((j+1:ℕ):ℝ)*Real.sqrt (subsetElem Finset.univ t (j+1)/subsetElem Finset.univ t j):ℝ):ℂ) • subsetQ t (j+1):=by
  let E:=subsetElem Finset.univ t j
  let F:=subsetElem Finset.univ t (j+1)
  let v:=inversePairForm (fun i=>Real.sqrt (t i))
  have hs:star (twoFormLower v) (gradeEmbed (twoPower v j))=gradeEmbed (twoPower v (j+1)):=by
    rw [twoForm_creation_grade,twoPower,gradeEmbed_regrade,←wedgeFock_grade,←wedgeFock_grade]
    exact wedgeFock_even_comm_all (gradeEmbed v) _ (gradeEmbed_even v (by decide))
  rw [subsetQ_scale_power t j,subsetQ_scale_power t (j+1),map_smul]
  change ((Real.sqrt (normSq (twoPower v j)):ℂ)⁻¹) • star (twoFormLower v) (gradeEmbed (twoPower v j))=_
  rw [hs,smul_smul,subset_power_normSq t ht j,subset_power_normSq t ht (j+1)]
  congr 1
  have hE:0<Real.sqrt E:=Real.sqrt_pos.2 he
  have hF:0<Real.sqrt F:=Real.sqrt_pos.2 he'
  change (Real.sqrt ((j.factorial:ℝ)^2*E):ℂ)⁻¹=
    (((j+1:ℕ):ℝ)*Real.sqrt (F/E):ℝ)*((Real.sqrt (((j+1).factorial:ℝ)^2*F):ℂ)⁻¹)
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _),
    Real.sqrt_div he'.le]
  push_cast
  rw [Nat.factorial_succ,Nat.cast_mul]
  have hfac:(j.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero j
  have hj1:((j+1:ℕ):ℂ)≠0:=by exact_mod_cast Nat.succ_ne_zero j
  have hE0:(Real.sqrt E:ℂ)≠0:=by exact_mod_cast hE.ne'
  have hF0:(Real.sqrt F:ℂ)≠0:=by exact_mod_cast hF.ne'
  field_simp [hfac,hj1,hE0,hF0]
  unfold E F at *
  simp only [Nat.cast_add,Nat.cast_one]
  <;> ring

end YangEvenCuts
