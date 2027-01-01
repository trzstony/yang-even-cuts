import YangEvenCuts.PairAffineRow
import YangEvenCuts.PairAffineMass
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n m:ℕ}

theorem pairAffine_frame_lower (w:Form (2*n) 2) (e:Frame (2*n)) (b:Fin n→ℝ)
    (he:∀ I,w I=∑ j,(b j:ℂ)*wedge (e.vec (evenCoord j)) (e.vec (oddCoord j)) I)
    (v:PlaneFock n) :
    twoFormLower w (frameExteriorMap e v)=frameExteriorMap e (weightedLower b v) := by
  rw [twoFormLower_frame w e b he,weightedLower,LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  simp only [LinearMap.smul_apply,mul_apply_eq_comp,lowerPlane,map_smul,frameExteriorMap_ann]

theorem pairAffine_frame_upper (w:Form (2*n) 2) (e:Frame (2*n)) (b:Fin n→ℝ)
    (he:∀ I,w I=∑ j,(b j:ℂ)*wedge (e.vec (evenCoord j)) (e.vec (oddCoord j)) I)
    (v:PlaneFock n) :
    star (twoFormLower w) (frameExteriorMap e v)=frameExteriorMap e (star (weightedLower b) v) := by
  rw [twoFormLower_frame w e b he,weightedLower_star,star_sum,LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  simp only [star_smul,star_mul,Complex.star_def,Complex.conj_ofReal,LinearMap.smul_apply,mul_apply_eq_comp,lowerPlane,map_smul,Reused.star_ann,frameExteriorMap_cre]

noncomputable def pairKappa (n m:ℕ):ℝ:=(m:ℝ)*((n:ℝ)-m+1)/n

theorem pairAffine_intersect (n m:ℕ) (hn:0<n) (hm:1≤m) (hmn:m≤n)
    (g lam:ℝ) (h₁:lam≤((n:ℝ)-m+1)*g/2)
    (h₂:lam≤m-((m:ℝ)-1)*g/2) : lam≤pairKappa n m := by
  have hm':0≤(m:ℝ)-1:=by
    have hh:(1:ℝ)≤m:=by exact_mod_cast hm
    linarith
  have hmn':(m:ℝ)≤n:=by exact_mod_cast hmn
  have hn':0<(n:ℝ):=by exact_mod_cast hn
  have ha:=mul_le_mul_of_nonneg_left h₁ hm'
  have hb:=mul_le_mul_of_nonneg_left h₂ (show 0≤(n:ℝ)-m+1 by linarith)
  unfold pairKappa
  apply (le_div_iff₀ hn').mpr
  linarith only [ha,hb]

/-- Occupation of the physical two-form, equal to the expectation of the
weighted plane numbers in any unitary skew frame. -/
noncomputable def twoFormOccupation (w:Form (2*n) 2) (v:PlaneFock n):ℝ:=
  ‖v‖^2-(‖star (twoFormLower w) v‖^2-‖twoFormLower w v‖^2)

theorem pairAffine_physical (hn:0<n) (hm:1≤m) (hmn:m≤n)
    (w:Form (2*n) 2) (hw:IsUnit w) (v:Form (2*n) (2*m)) (hv:IsUnit v) :
    let g:=twoFormOccupation w (gradeEmbed v)
    let lam:=‖twoFormLower w (gradeEmbed v)‖^2
    lam≤((n:ℝ)-m+1)*g/2 ∧ lam≤m-((m:ℝ)-1)*g/2 ∧ lam≤pairKappa n m := by
  obtain ⟨e,b,hb,hbn,he⟩:=twoForm_unit_frame n w hw
  obtain ⟨u,hu⟩:=frameExteriorForm_surjective e (2*m) v
  have hframe:gradeEmbed v=frameExteriorMap e (gradeEmbed u):=by rw [←hu,frameExteriorForm_embed]
  have hvn:‖gradeEmbed v‖^2=1:=by rw [gradeEmbed_norm]; exact hv
  have hun:‖gradeEmbed u‖^2=1:=by rw [hframe,frameExteriorMap_norm] at hvn; exact hvn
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
  have hh₂ : lam≤m-((m:ℝ)-1)*g/2:=by
    have h:=hup.trans (mul_le_mul_of_nonneg_left hum (show 0≤((m+1:ℕ):ℝ) by positivity))
    push_cast at h
    unfold lam g
    rw [hun] at h hcom
    linarith only [h,hcom]
  exact ⟨hh₁,hh₂,pairAffine_intersect n m hn hm hmn g lam hh₁ hh₂⟩
end
end YangEvenCuts
