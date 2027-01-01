import YangEvenCuts.PairOccupation
import YangEvenCuts.FrameExteriorAnn
import YangEvenCuts.TwoFormLowerBridge
import YangEvenCuts.NormalizedContraction

namespace YangEvenCuts
open scoped BigOperators
section
variable {n:ℕ}

theorem twoFormLower_occupation {k:ℕ} (w:Form (2*n) 2) (hw:IsUnit w) (x:Form (2*n) k) :
    ‖twoFormLower w (gradeEmbed x)‖^2≤(k:ℝ)/2*‖gradeEmbed x‖^2 := by
  obtain ⟨e,c,hc,hcn,he⟩:=twoForm_unit_frame n w hw
  obtain ⟨y,hy⟩:=frameExteriorForm_surjective e k x
  have hf:gradeEmbed x=frameExteriorMap e (gradeEmbed y):=by rw [←hy,frameExteriorForm_embed]
  let G:=fun i:Fin n=>‖Reused.ann (oddCoord i) (Reused.ann (evenCoord i) (gradeEmbed y))‖
  have hnorm:‖twoFormLower w (gradeEmbed x)‖≤∑ i:Fin n,c i*G i:=by
    rw [twoFormLower_frame w e c he,LinearMap.sum_apply,hf]
    simp only [LinearMap.smul_apply,mul_apply_eq_comp,←frameExteriorMap_ann]
    calc
      _ ≤ ∑ i:Fin n,‖(c i:ℂ) • frameExteriorMap e (Reused.ann (oddCoord i) (Reused.ann (evenCoord i) (gradeEmbed y)))‖ :=norm_sum_le _ _
      _ = _ := by simp [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hc _),frameExteriorMap_norm,G]
  have hCS:=Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) Finset.univ c G
  rw [hcn,one_mul] at hCS
  have hs:=pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  calc
    _ ≤ _ := hs
    _ ≤ _ := hCS
    _ ≤ (k:ℝ)/2*‖gradeEmbed y‖^2 := physicalPair_occupation_bound y
    _ = _ := by rw [hf,frameExteriorMap_norm]

theorem normalizedLower_occupation {k:ℕ} (S:ℝ) (hS:0<S) (hk:(k:ℝ)/4≤S)
    (w:Form (2*n) 2) (hw:IsUnit w) (x:Form (2*n) k) (hx:IsUnit x) :
    ‖normalizedLower S w (gradeEmbed x)‖^2≤2 := by
  have h:=twoFormLower_occupation w hw x
  rw [gradeEmbed_norm,show normSq x=1 from hx,mul_one] at h
  rw [normalizedLower_norm S hS,div_pow,Real.sq_sqrt hS.le]
  exact (div_le_iff₀ hS).mpr (by linarith)

end
end YangEvenCuts
