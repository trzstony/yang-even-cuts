import YangEvenCuts.ActualSlotMomentError
import YangEvenCuts.NormalizedContraction
import YangEvenCuts.ContractionErrorScaling

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
noncomputable local instance realHilbertPSB (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal
local instance finiteHilbertPSB (d k:ℕ) : FiniteDimensional ℝ (HilbertForm d k) :=
  FiniteDimensional.trans ℝ ℂ (HilbertForm d k)
section
variable {r s t:ℕ}
local notation "n" => r+s+t
local notation "d" => 2*(r+s+t)
local notation "X" => HilbertForm d (2*r)
local notation "Y" => HilbertForm d (2*s)
local notation "Z" => HilbertForm d (2*t)

noncomputable def physicalSlot (x:X) (y:Y) (z:Z) : Fin 3 → PlaneFock n :=
  Fin.cases (gradeEmbed (WithLp.ofLp x)) (Fin.cases (gradeEmbed (WithLp.ofLp y))
    (fun _ => gradeEmbed (WithLp.ofLp z)))

def physicalSlotR (R₁ R₂ R₃:ℝ) : Fin 3 → ℝ :=
  Fin.cases R₁ (Fin.cases R₂ (fun _ => R₃))

theorem physicalSlot_norm (x:X) (y:Y) (z:Z) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1) (j:Fin 3) :
    ‖physicalSlot x y z j‖=1 := by
  have h (k:ℕ) (a:HilbertForm d k) (ha:‖a‖=1) : ‖gradeEmbed (WithLp.ofLp a)‖=1 := by
    have hh : ‖gradeEmbed (WithLp.ofLp a)‖^2=1 := by
      rw [gradeEmbed_norm,← hilbertForm_normSq,ha,one_pow]
    nlinarith [norm_nonneg (gradeEmbed (WithLp.ofLp a))]
  fin_cases j
  · exact h _ x hx
  · exact h _ y hy
  · exact h _ z hz

/- Uniform product bound suffices for both the genuine concentration
estimate and all operator residuals on each actual exterior slot. -/
set_option maxHeartbeats 250000 in
set_option maxRecDepth 4096 in
theorem physical_slot_concentration_bundle (w:Form d 2)
    (R₁ R₂ R₃ u:ℝ) (hu:0<u) (hR:∀ j,0<physicalSlotR R₁ R₂ R₃ j)
    (hRu:∀ j,u≤8*Real.sqrt (physicalSlotR R₁ R₂ R₃ j))
    (x:X) (y:Y) (z:Z) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (h:‖directGramExp (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ (u/2) ((Real.sqrt 3)⁻¹ • realThreeVec x y z)‖*
       ‖directGramExp (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ (-(u/2)) ((Real.sqrt 3)⁻¹ • realThreeVec x y z)‖≤2)
    (j:Fin 3) :
    let p := threeGramWeights w x y z j
    let q := fun i => threeGramRates (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ j i-physicalCenter w R₁ R₂ R₃ x y z
    let A := normalizedLower (physicalSlotR R₁ R₂ R₃ j) w
    let f := physicalSlot x y z j
    (∑ i,p i*Real.exp (u*|q i|))≤24 ∧
    |‖A f‖-physicalCenter w R₁ R₂ R₃ x y z|≤16/u ∧
    ‖centeredQuad A f‖≤32/u*‖A f‖+640/u^2 := by
  let m := physicalCenter w R₁ R₂ R₃ x y z
  have hm : 0≤m := physicalCenter_nonneg w R₁ R₂ R₃ x y z
  have hM := directGram_joint_moments (r:=r) (s:=s) (t:=t) w R₁ R₂ R₃ u hu x y z hx hy hz h j
  refine ⟨hM.1,?_⟩
  have hp := hR j
  have hpu := hRu j
  fin_cases j
  · have hh := grade_slot_concentration_error w R₁ m u hp hm hu hpu x hx hM.2.1 hM.2.2
    change |‖normalizedLower R₁ w (gradeEmbed (WithLp.ofLp x))‖-m|≤16/u ∧
      ‖centeredQuad (normalizedLower R₁ w) (gradeEmbed (WithLp.ofLp x))‖≤
        32/u*‖normalizedLower R₁ w (gradeEmbed (WithLp.ofLp x))‖+640/u^2
    rw [normalizedLower_centeredQuad R₁ hp,normalizedLower_norm R₁ hp]
    exact hh
  · have hh := grade_slot_concentration_error w R₂ m u hp hm hu hpu y hy hM.2.1 hM.2.2
    change |‖normalizedLower R₂ w (gradeEmbed (WithLp.ofLp y))‖-m|≤16/u ∧
      ‖centeredQuad (normalizedLower R₂ w) (gradeEmbed (WithLp.ofLp y))‖≤
        32/u*‖normalizedLower R₂ w (gradeEmbed (WithLp.ofLp y))‖+640/u^2
    rw [normalizedLower_centeredQuad R₂ hp,normalizedLower_norm R₂ hp]
    exact hh
  · have hh := grade_slot_concentration_error w R₃ m u hp hm hu hpu z hz hM.2.1 hM.2.2
    change |‖normalizedLower R₃ w (gradeEmbed (WithLp.ofLp z))‖-m|≤16/u ∧
      ‖centeredQuad (normalizedLower R₃ w) (gradeEmbed (WithLp.ofLp z))‖≤
        32/u*‖normalizedLower R₃ w (gradeEmbed (WithLp.ofLp z))‖+640/u^2
    rw [normalizedLower_centeredQuad R₃ hp,normalizedLower_norm R₃ hp]
    exact hh

end
end YangEvenCuts
