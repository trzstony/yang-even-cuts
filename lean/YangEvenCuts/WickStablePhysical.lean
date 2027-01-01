import YangEvenCuts.WickStableFactor
import YangEvenCuts.WickLowerExpWeight

namespace YangEvenCuts
attribute [local irreducible] expGram
section
variable {n:ℕ}

noncomputable def wickHTest (H:Matrix (Fin (2*n)) (Fin (2*n)) ℂ) (α c:ℝ) : WickOp (2*n) :=
  ((Real.exp (-α*c):ℝ):ℂ) •
    (NormedSpace.exp ((α:ℂ) • wickCLM (physicalOneBody H)):WickCLM (2*n)).toLinearMap

noncomputable def wickWTest (w:Form (2*n) 2) (α c:ℝ) : WickOp (2*n) :=
  ((Real.exp (-α*c):ℝ):ℂ) • expGram (twoFormLower w) α

noncomputable def wickPhysicalTests (b α S μ:ℝ) (w₀:Form (2*n) 2) : Set (WickOp (2*n)) :=
  {Q | (∃ H:Matrix (Fin (2*n)) (Fin (2*n)) ℂ,
    H.IsHermitian ∧ wickHSsq H=1 ∧ Q=wickHTest H α (b*(Matrix.trace H).re)) ∨
    (∃ w:Form (2*n) 2, IsUnit w ∧ w=w₀ ∧ Q=wickWTest w α (Real.sqrt (S*μ))) ∨
    (∃ w:Form (2*n) 2, IsUnit w ∧ inner w₀ w=0 ∧ Q=wickWTest w α 0)}

private theorem wickFactor_with_coeff {q J a:ℕ} (hq:2≤q) (hJ:1≤J) (ha:a≤2*J)
    {α z:ℝ} (hα:0≤α) (hα':α≤1) (hz:0≤z) (hz':z≤1) :
    3*((q:ℝ)^(6*a)*z)*Real.exp (2*α*(2*(a+1:ℝ)*Real.sqrt 2))≤wickStableK q J := by
  calc
    _ ≤ 3*(q:ℝ)^(6*a)*Real.exp (2*α*(2*(a+1:ℝ)*Real.sqrt 2)) := by
      gcongr
      exact mul_le_of_le_one_right (by positivity) hz'
    _ ≤ _ := wickStableFactor hq hJ ha hα hα'

private theorem wickHFactor_with_coeff {q J a:ℕ} (hq:2≤q) (hJ:1≤J) (ha:a≤2*J)
    {α z:ℝ} (hα:0≤α) (hα':α≤1) (hz:0≤z) (hz':z≤1) :
    (q:ℝ)^(6*a)*z*Real.exp (α*(2*(a+1:ℝ)*Real.sqrt 2))≤wickStableK q J := by
  calc
    _ ≤ 3*((q:ℝ)^(6*a)*z)*Real.exp (2*α*(2*(a+1:ℝ)*Real.sqrt 2)) := by
      apply mul_le_mul
      · linarith [show 0≤(q:ℝ)^(6*a)*z by positivity]
      · apply Real.exp_le_exp.mpr
        nlinarith [show 0≤ α*(2*(a+1:ℝ)*Real.sqrt 2) by positivity]
      · positivity
      · positivity
    _ ≤ _ := wickFactor_with_coeff hq hJ ha hα hα' hz hz'

private theorem centered_weight {d:ℕ} (Q X:WickOp d) (ξ:Reused.Fk (Fin d)) (z:ℂ) (K:ℝ)
    (h:‖Q (X ξ)‖≤K*‖Q ξ‖) :
    ‖(z • Q) (X ξ)‖≤K*‖(z • Q) ξ‖ := by
  rw [LinearMap.smul_apply,LinearMap.smul_apply,norm_smul,norm_smul]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg z)).trans_eq (by ring)

private theorem scalar_mul_bound (x y A K:ℝ) (hy:0≤y) (h₁:x≤A*y) (h₂:A≤K) : x≤K*y :=
  h₁.trans (mul_le_mul_of_nonneg_right h₂ hy)

private theorem centered_factor_bound {d:ℕ} (Q X:WickOp d) (ξ:Reused.Fk (Fin d)) (z:ℂ) (A K:ℝ)
    (h:‖Q (X ξ)‖≤A*‖Q ξ‖) (hA:A≤K) :
    ‖(z • Q) (X ξ)‖≤K*‖(z • Q) ξ‖ :=
  centered_weight Q X ξ z K (scalar_mul_bound _ _ A K (norm_nonneg (Q ξ)) h hA)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 200000 in
theorem wickWTest_letter_raw (b α c:ℝ) (w:Form (2*n) 2) (hw:IsUnit w) {q J a:ℕ}
    (hq:2≤q) (hJ:1≤J) (ha:a≤2*J) (hJq:2*J≤q)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n):ℝ)≤q)
    (hα:0≤α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (v:Form ((2*n)+(2*n)) a) (hv:‖gradeEmbed v‖≤1) (x:Reused.Fk (Fin (2*n))) (hx:FockDegreeLE (2*q) x) :
    ‖wickWTest w α c (wickFock b (gradeEmbed v) x)‖≤wickStableK q J*‖wickWTest w α c x‖ := by
  have hf:3*((q:ℝ)^(6*a)*‖gradeEmbed v‖)*Real.exp (2*α*(2*(a+1:ℝ)*Real.sqrt (2*normSq w)))≤wickStableK q J := by
    rw [show normSq w=1 from hw,mul_one]
    exact wickFactor_with_coeff hq hJ ha hα hα' (norm_nonneg _) hv
  have hh := @wickLower_exp_weight n b a q hq (ha.trans hJq) hb hb' hd w hw v x hx α hα hr
  unfold wickWTest
  exact @centered_factor_bound (2*n) (expGram (twoFormLower w) α) (wickFock b (gradeEmbed v)) x
    ((Real.exp (-α*c):ℝ):ℂ)
    (3*((q:ℝ)^(6*a)*‖gradeEmbed v‖)*Real.exp (2*α*(2*(a+1:ℝ)*Real.sqrt (2*normSq w))))
    (wickStableK q J) hh hf


theorem wickWTest_letter (b α c:ℝ) (w:Form (2*n) 2) (hw:IsUnit w) {q J:ℕ}
    (hq:2≤q) (hJ:1≤J) (hJq:2*J≤q)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n):ℝ)≤q)
    (hα:0≤α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (u:WickBoundedLetter (2*n) J) (x:Reused.Fk (Fin (2*n))) (hx:FockDegreeLE (2*q) x) :
    ‖wickWTest w α c (wickFock b (gradeEmbed u.coeff) x)‖≤wickStableK q J*‖wickWTest w α c x‖ :=
  wickWTest_letter_raw (n:=n) b α c w hw hq hJ u.degree_le hJq hb hb' hd hα hα' hr u.coeff u.norm_le x hx

set_option maxRecDepth 2048 in
theorem wickHTest_letter (b α c:ℝ) (H:Matrix (Fin (2*n)) (Fin (2*n)) ℂ) (hH:wickHSsq H=1) {q J:ℕ}
    (hq:2≤q) (hJ:1≤J) (hJq:2*J≤q)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n):ℝ)≤q)
    (hα:0≤α) (hα':α≤1)
    (u:WickBoundedLetter (2*n) J) (x:Reused.Fk (Fin (2*n))) (hx:FockDegreeLE (2*q) x) :
    ‖wickHTest H α c (wickFock b (gradeEmbed u.coeff) x)‖≤wickStableK q J*‖wickHTest H α c x‖ := by
  let Q:WickOp (2*n):=(NormedSpace.exp ((α:ℂ) • wickCLM (physicalOneBody H)):WickCLM (2*n)).toLinearMap
  let X:WickOp (2*n):=wickFock b (gradeEmbed u.coeff)
  let z:ℝ:=‖gradeEmbed u.coeff‖
  let a:=u.degree
  let C:=(q:ℝ)^(6*a)*z*Real.exp (α*(2*(a+1:ℝ)*Real.sqrt 2))
  have hf:C≤wickStableK q J:=wickHFactor_with_coeff hq hJ u.degree_le hα hα' (norm_nonneg _) u.norm_le
  have hh:=wickOneBody_exp_weight b hq (u.degree_le.trans hJq) hb hb' (by push_cast; exact hd) H α hα u.coeff x hx
  rw [hH,mul_one] at hh
  have hW:‖Q (X x)‖≤C*‖Q x‖:=hh
  have hW':‖Q (X x)‖≤wickStableK q J*‖Q x‖:=
    scalar_mul_bound ‖Q (X x)‖ ‖Q x‖ C _ (norm_nonneg (Q x)) hW hf
  exact centered_weight Q X x _ _ hW'

theorem wickPhysicalTests_letter (b α S μ:ℝ) (w₀:Form (2*n) 2) {q J:ℕ}
    (hq:2≤q) (hJ:1≤J) (hJq:2*J≤q)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n):ℝ)≤q)
    (hα:0≤α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (Q:WickOp (2*n)) (hQ:Q∈wickPhysicalTests b α S μ w₀)
    (u:WickBoundedLetter (2*n) J) (x:Reused.Fk (Fin (2*n))) (hx:FockDegreeLE (2*q) x) :
    ‖Q (wickFock b (gradeEmbed u.coeff) x)‖≤wickStableK q J*‖Q x‖ := by
  rcases hQ with ⟨H,_,hH,rfl⟩|⟨w,hw,_,rfl⟩|⟨w,hw,_,rfl⟩
  · exact wickHTest_letter b α _ H hH hq hJ hJq hb hb' hd hα hα' u x hx
  · exact wickWTest_letter b α _ w hw hq hJ hJq hb hb' hd hα hα' hr u x hx
  · exact wickWTest_letter b α _ w hw hq hJ hJq hb hb' hd hα hα' hr u x hx

end
end YangEvenCuts
