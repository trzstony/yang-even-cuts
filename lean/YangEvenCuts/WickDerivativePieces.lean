import YangEvenCuts.WickLowerNorm
import YangEvenCuts.WickCrudeBound

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

structure WickGradePiece (d:ℕ) where
  deg:ℕ
  coeff:Form (d+d) deg

noncomputable def WickGradePiece.vec (p:WickGradePiece d) : Reused.Fk (WickLabel d):=gradeEmbed p.coeff
noncomputable def WickGradePiece.size (p:WickGradePiece d) : ℝ:=‖p.vec‖

noncomputable def wickDerivativeFirst (M:Matrix (WickLabel d) (WickLabel d) ℂ) (p:WickGradePiece d):WickGradePiece d :=
  ⟨p.deg,Classical.choose (physicalOneBody_grade M p.coeff)⟩

noncomputable def wickDerivativeSecond (b:ℝ) (M:Matrix (WickLabel d) (WickLabel d) ℂ) (p:WickGradePiece d):WickGradePiece d :=
  ⟨p.deg-2,Classical.choose (physicalSkewLower_grade (wickDprime b M) p.coeff)⟩

theorem wickDerivativeFirst_vec (M:Matrix (WickLabel d) (WickLabel d) ℂ) (p:WickGradePiece d) :
    (wickDerivativeFirst M p).vec=physicalOneBody M p.vec :=
  (Classical.choose_spec (physicalOneBody_grade M p.coeff)).symm

theorem wickDerivativeSecond_vec (b:ℝ) (M:Matrix (WickLabel d) (WickLabel d) ℂ) (p:WickGradePiece d) :
    (wickDerivativeSecond b M p).vec=physicalSkewLower (wickDprime b M) p.vec :=
  (Classical.choose_spec (physicalSkewLower_grade (wickDprime b M) p.coeff)).symm

theorem WickGradePiece.support (p:WickGradePiece d) : FockDegreeLE p.deg p.vec:=gradeEmbed_degreeLE p.coeff

theorem wickDerivativeFirst_bound (M:Matrix (WickLabel d) (WickLabel d) ℂ) (p:WickGradePiece d) :
    (wickDerivativeFirst M p).size≤Real.sqrt (wickHSsq M)*(p.deg+1:ℝ)*p.size := by
  rw [WickGradePiece.size,wickDerivativeFirst_vec]
  exact physicalOneBody_band_norm M p.deg p.vec p.support

theorem wickDerivativeSecond_bound (b:ℝ) (hb:0≤b) (hb':b≤1)
    (M:Matrix (WickLabel d) (WickLabel d) ℂ) (p:WickGradePiece d) :
    (wickDerivativeSecond b M p).size≤Real.sqrt (wickHSsq M)*(p.deg:ℝ)*p.size := by
  rw [WickGradePiece.size,wickDerivativeSecond_vec]
  have h:=physicalSkewLower_band_norm (wickDprime b M) p.deg p.vec p.support
  refine h.trans ?_
  have hs:Real.sqrt (wickHSsq (wickDprime b M))≤2*Real.sqrt (wickHSsq M):=by
    have hh:=Real.sqrt_le_sqrt (wickDprime_HS b hb hb' M)
    rwa [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]] at hh
  calc
    _ ≤ (1/2:ℝ)*(2*Real.sqrt (wickHSsq M))*(p.deg:ℝ)*‖p.vec‖:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (by positivity)) (norm_nonneg _)
    _ = _:=by unfold WickGradePiece.size; ring

noncomputable def wickDerivativePieces (b:ℝ) (M:Matrix (WickLabel d) (WickLabel d) ℂ)
    (p:WickGradePiece d):List (WickGradePiece d):=[wickDerivativeFirst M p,wickDerivativeSecond b M p]

theorem wickDerivativePieces_sum (b:ℝ) (M:Matrix (WickLabel d) (WickLabel d) ℂ) (p:WickGradePiece d) :
    ((wickDerivativePieces b M p).map WickGradePiece.vec).sum=wickAuxDerivative b M p.vec := by
  simp [wickDerivativePieces,wickDerivativeFirst_vec,wickDerivativeSecond_vec,wickAuxDerivative,LinearMap.add_apply]

theorem wickDerivativePieces_deg (b:ℝ) (M:Matrix (WickLabel d) (WickLabel d) ℂ) (p z:WickGradePiece d)
    (hz:z∈wickDerivativePieces b M p) : z.deg≤p.deg := by
  simp [wickDerivativePieces] at hz
  rcases hz with rfl|rfl
  · rfl
  · exact Nat.sub_le _ _

theorem wickDerivativePieces_bound (b:ℝ) (hb:0≤b) (hb':b≤1)
    (M:Matrix (WickLabel d) (WickLabel d) ℂ) (p:WickGradePiece d) (a:ℕ) (ha:p.deg≤a) :
    ((wickDerivativePieces b M p).map WickGradePiece.size).sum≤
      (2*(a+1:ℝ)*Real.sqrt (wickHSsq M))*p.size := by
  simp only [wickDerivativePieces,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  have h₁:=wickDerivativeFirst_bound M p
  have h₂:=wickDerivativeSecond_bound b hb hb' M p
  calc
    _ ≤ _ := add_le_add h₁ h₂
    _ ≤ _ := by
      have hp:0≤p.size:=norm_nonneg _
      have hh:((p.deg:ℝ)+1)+(p.deg:ℝ)≤2*(a+1:ℝ):=by exact_mod_cast (show p.deg+1+p.deg≤2*(a+1) by omega)
      calc
        _ = (((p.deg:ℝ)+1)+(p.deg:ℝ))*Real.sqrt (wickHSsq M)*p.size:=by ring
        _ ≤ _ :=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _)) hp

end
end YangEvenCuts
