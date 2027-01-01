import YangEvenCuts.PairAffineFrame
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n m:ℕ}

theorem pairAffine_homogeneous (hn:0<n) (hm:1≤m) (hmn:m≤n)
    (w:Form (2*n) 2) (hw:IsUnit w) (v:Form (2*n) (2*m)) :
    let g:=twoFormOccupation w (gradeEmbed v)
    let lam:=‖twoFormLower w (gradeEmbed v)‖^2
    lam≤((n:ℝ)-m+1)*g/2 ∧
    lam≤m*‖gradeEmbed v‖^2-((m:ℝ)-1)*g/2 ∧
    lam≤pairKappa n m*‖gradeEmbed v‖^2 := by
  obtain ⟨e,b,hb,hbn,he⟩:=twoForm_unit_frame n w hw
  obtain ⟨u,hu⟩:=frameExteriorForm_surjective e (2*m) v
  have hframe:gradeEmbed v=frameExteriorMap e (gradeEmbed u):=by rw [←hu,frameExteriorForm_embed]
  dsimp only
  rw [twoFormOccupation,hframe,pairAffine_frame_lower w e b he,pairAffine_frame_upper w e b he]
  simp only [frameExteriorMap_norm]
  have hcom:=affine_weighted_comm_expect b hbn (gradeEmbed u)
  let lam:=‖weightedLower b (gradeEmbed u)‖^2
  let g:=affineOccupation b (gradeEmbed u)
  have hg:‖gradeEmbed u‖^2-(‖star (weightedLower b) (gradeEmbed u)‖^2-lam)=g:=by unfold lam g; linarith only [hcom]
  rw [show ‖gradeEmbed u‖^2-(‖star (weightedLower b) (gradeEmbed u)‖^2-‖weightedLower b (gradeEmbed u)‖^2)=g from hg]
  have hl:=pairAffine_lower_row hm hmn b u
  have hmass:=affine_lower_mass b (gradeEmbed u)
  have hup:=pairAffine_upper_row b u
  have hum:=affine_upper_mass b hbn (gradeEmbed u)
  have hh₁ : lam≤((n:ℝ)-m+1)*g/2:=by
    have h:=hl.trans (mul_le_mul_of_nonneg_left hmass (show 0≤((n-m+1:ℕ):ℝ) by positivity))
    push_cast [Nat.cast_sub hmn] at h
    unfold lam g; linarith only [h]
  have hh₂ : lam≤m*‖gradeEmbed u‖^2-((m:ℝ)-1)*g/2:=by
    have h:=hup.trans (mul_le_mul_of_nonneg_left hum (show 0≤((m+1:ℕ):ℝ) by positivity))
    push_cast at h
    unfold lam g
    linarith only [h,hcom]
  refine ⟨hh₁,hh₂,?_⟩
  have hm':0≤(m:ℝ)-1:=by
    have h:(1:ℝ)≤m:=by exact_mod_cast hm
    linarith
  have hmn':(m:ℝ)≤n:=by exact_mod_cast hmn
  have hn':0<(n:ℝ):=by exact_mod_cast hn
  have ha:=mul_le_mul_of_nonneg_left hh₁ hm'
  have hb:=mul_le_mul_of_nonneg_left hh₂ (show 0≤(n:ℝ)-m+1 by linarith)
  unfold pairKappa
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hn').mpr
  linarith only [ha,hb]

theorem pairAffine_zero_lower (w:Form (2*n) 2) (v:Form (2*n) 0) :
    twoFormLower w (gradeEmbed v)=0:=by
  ext S
  rw [twoFormLower_grade_support w v S (by omega)]
  rfl

theorem pairAffine_top_creation (w:Form (2*n) 2) (v:Form (2*n) (2*n)) :
    star (twoFormLower w) (gradeEmbed v)=0:=by
  rw [twoForm_creation_grade]
  ext S
  have hs:S.card≤2*n:=by simpa using Finset.card_le_univ S
  rw [gradeEmbed_support _ _ (by omega)]
  rfl
end
end YangEvenCuts
