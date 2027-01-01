import YangEvenCuts.WickOrderedWeight
import YangEvenCuts.CoshResidualAssembly
import YangEvenCuts.RankOneMoments

namespace YangEvenCuts
open scoped BigOperators
open Set
section
variable {n:ℕ}

private theorem scalar_weight (x y u v C:ℝ) (hy:0≤y) (hC:0≤C)
    (hL:x≤2*u) (hR:v≤Real.sqrt 2*y) (hm:u≤C*v) : x≤3*C*y := by
  have he:2*Real.sqrt 2≤(3:ℝ):=by nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg 2]
  calc
    x ≤ 2*u := hL
    _ ≤ 2*(C*v) := mul_le_mul_of_nonneg_left hm (by norm_num)
    _ ≤ 2*(C*(Real.sqrt 2*y)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hC) (by norm_num)
    _ = (2*Real.sqrt 2)*C*y := by ring
    _ ≤ 3*C*y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hC) hy

private theorem ordered_compare_scalar (x y L R C : ℝ)
    (hx:0≤x) (hy:0≤y) (hL:0≤L) (hR:0≤R) (hC:0≤C)
    (h₁:x^2/4≤L) (h₂:R≤2*y^2)
    (hm:Real.sqrt L≤C*Real.sqrt R) : x≤3*C*y := by
  have hleft:x≤2*Real.sqrt L:=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hL]
    linarith
  have hright:Real.sqrt R≤Real.sqrt 2*y:=by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rwa [mul_pow,Real.sq_sqrt (by norm_num)]
  exact scalar_weight x y _ _ C hy hC hleft hright hm

section Generic
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem ordered_exp_weight_from_comparison (A:EndOp E) (n:ℕ) (ξ y:E) (α C:ℝ) (hC:0≤C)
    (h₁:expGramQuad A y (2*α)/4≤orderedH A n y (2*α))
    (h₂:orderedH A n ξ (2*α)≤2*expGramQuad A ξ (2*α))
    (hm:Real.sqrt (orderedH A n y (2*α))≤C*Real.sqrt (orderedH A n ξ (2*α))) :
    ‖expGram A α y‖≤3*C*‖expGram A α ξ‖ := by
  rw [←expGram_norm_sq A y α] at h₁
  rw [←expGram_norm_sq A ξ α] at h₂
  exact ordered_compare_scalar _ _ _ _ C
    (norm_nonneg (expGram A α y)) (norm_nonneg (expGram A α ξ))
    (orderedH_nonneg A n y (2*α)) (orderedH_nonneg A n ξ (2*α)) hC h₁ h₂ hm

end Generic

set_option maxRecDepth 2048 in
theorem wickLower_ordered_to_exp (w:Form (2*n) 2) (hw:IsUnit w)
    (ξ y:PlaneFock n) (α C:ℝ) (hα:0≤α) (hr:2*α≤orderedRadius) (hC:0≤C)
    (hm:Real.sqrt (orderedH (twoFormLower w) n y (2*α))≤
      C*Real.sqrt (orderedH (twoFormLower w) n ξ (2*α))) :
    ‖expGram (twoFormLower w) α y‖≤3*C*‖expGram (twoFormLower w) α ξ‖ := by
  have hu:2*α∈Icc 0 orderedRadius:=⟨by positivity,hr⟩
  have h₁:= (twoForm_ordered_power (n:=n) w hw false y (2*α) hu).1
  have h₂:= (twoForm_ordered_power (n:=n) w hw false ξ (2*α) hu).2
  exact ordered_exp_weight_from_comparison (twoFormLower w) n ξ y α C hC h₁ h₂ hm

set_option maxRecDepth 2048 in
set_option maxHeartbeats 200000 in
theorem wickLower_exp_weight (b:ℝ) {a q:ℕ} (hq:2≤q) (ha:a≤q)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n):ℝ)≤q)
    (w:Form (2*n) 2) (hw:IsUnit w) (v:Form ((2*n)+(2*n)) a)
    (ξ:Reused.Fk (Fin (2*n))) (hξ:FockDegreeLE (2*q) ξ)
    (α:ℝ) (hα:0≤α) (hr:2*α≤orderedRadius) :
    ‖expGram (twoFormLower w) α (wickFock b (gradeEmbed v) ξ)‖≤
      3*((q:ℝ)^(6*a)*‖gradeEmbed v‖)*Real.exp (2*α*(2*(a+1:ℝ)*Real.sqrt (2*normSq w)))*
      ‖expGram (twoFormLower w) α ξ‖ := by
  let A:=twoFormLower w
  let y:=wickFock b (gradeEmbed v) ξ
  let C:ℝ:=(q:ℝ)^(6*a)*‖gradeEmbed v‖*Real.exp (2*α*(2*(a+1:ℝ)*Real.sqrt (2*normSq w)))
  have hC:0≤C:=by dsimp [C]; positivity
  have hmid:Real.sqrt (orderedH A n y (2*α))≤C*Real.sqrt (orderedH A n ξ (2*α)):=
    wickLower_ordered_weight b (n:=n) (d':=n) hq ha hb hb' hd w v ξ hξ (2*α) (by positivity)
  have hh := wickLower_ordered_to_exp w hw ξ y α C hα hr hC hmid
  have he (a b c d:ℝ):3*(a*b*c)*d=3*(a*b)*c*d:=by ring
  exact hh.trans_eq (he _ _ _ _)

end
end YangEvenCuts
