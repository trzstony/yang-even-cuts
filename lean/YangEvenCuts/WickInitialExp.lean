import YangEvenCuts.WickStablePhysical
import YangEvenCuts.ConcentrationLemma42

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section General
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem centered_expGram_norm_sq (A:EndOp E) (x:E) (α c:ℝ) :
    ‖(((Real.exp (-α*c):ℝ):ℂ) • expGram A α) x‖^2=
    expMoment (spectralWeights A x) (fun i=>spectralRate A i-c) (2*α) := by
  rw [LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_pow,expGram_norm_sq,expGram_centered_moment,←Real.exp_nat_mul]
  congr 2
  ring

theorem abs_expMoment_shift {ι:Type*} [Fintype ι] (p v:ι→ℝ) (hp:∀ i,0≤p i)
    (m c α R u δ B:ℝ) (hR:0<R) (hα:0≤α) (hδ:|m-c/Real.sqrt R|≤δ)
    (hu:2*α*Real.sqrt R≤u)
    (h:∑ i,p i*Real.exp (u*|v i/Real.sqrt R-m|)≤B) :
    expMoment p (fun i=>v i-c) (2*α)≤Real.exp (2*α*Real.sqrt R*δ)*B := by
  have hs:0<Real.sqrt R:=Real.sqrt_pos.2 hR
  have ha:0≤2*α*Real.sqrt R:=by positivity
  have hrate (i:ι):2*α*(v i-c)≤u*|v i/Real.sqrt R-m|+2*α*Real.sqrt R*δ:=by
    have hp₁:=le_abs_self (v i/Real.sqrt R-m)
    have hp₂: m-c/Real.sqrt R≤δ:=(le_abs_self _).trans hδ
    calc
      _ = 2*α*Real.sqrt R*((v i/Real.sqrt R-m)+(m-c/Real.sqrt R)) := by field_simp; ring
      _ ≤ 2*α*Real.sqrt R*(|v i/Real.sqrt R-m|+δ):=mul_le_mul_of_nonneg_left (add_le_add hp₁ hp₂) ha
      _ = 2*α*Real.sqrt R*|v i/Real.sqrt R-m|+2*α*Real.sqrt R*δ := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hu (abs_nonneg _)) le_rfl
  unfold expMoment
  calc
    _ ≤ ∑ i,p i*Real.exp (u*|v i/Real.sqrt R-m|+2*α*Real.sqrt R*δ) :=
      Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hrate i)) (hp i)
    _ = Real.exp (2*α*Real.sqrt R*δ)*(∑ i,p i*Real.exp (u*|v i/Real.sqrt R-m|)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

end General
section
variable {r s t:ℕ}
local notation "n" => r+s+t
local notation "d" => 2*(r+s+t)
local notation "X" => HilbertForm d (2*r)
local notation "Y" => HilbertForm d (2*s)
local notation "Z" => HilbertForm d (2*t)
local notation "R₁" => particleR n r
local notation "R₂" => particleR n s
local notation "R₃" => particleR n t
local notation "K" => transferConstant d (2*r) (2*s) (2*t) R₁ R₂ R₃
local notation "u" => concentrationU r K
local notation "σ" => concentrationSigma r K

attribute [local irreducible] expGram

theorem wickWTest_from_concentration (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (x:X) (y:Y) (z:Z) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:(volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re=maxVolume d (2*r) (2*s) (2*t))
    (w:Form d 2) (hw:IsUnit w) (α c δ:ℝ) (hα:0≤α) (hu:2*α*Real.sqrt R₂≤u)
    (hc:|‖normalizedLower R₂ w (gradeEmbed (WithLp.ofLp y))‖-c/Real.sqrt R₂|≤δ) :
    ‖wickWTest w α c (gradeEmbed (WithLp.ofLp y))‖^2≤
      24*Real.exp (2*α*Real.sqrt R₂*(16*concentrationConstant*σ+δ)) := by
  have h:=maximizing_triple_concentration hr hrs hst x y z hx hy hz he w hw (1:Fin 3)
  let f:=gradeEmbed (WithLp.ofLp y)
  let m:=physicalCenter w R₁ R₂ R₃ x y z
  let p:=spectralWeights (twoFormLower w) f
  let v:=spectralRate (twoFormLower w)
  have hR:0<R₂:=actual_slotR_pos hr hrs hst (1:Fin 3)
  have hM:∑ i,p i*Real.exp (u*|v i/Real.sqrt R₂-m|)≤24:=h.1
  have hdist:|‖normalizedLower R₂ w f‖-m|≤16*concentrationConstant*σ:=h.2.1
  have hδ:|m-c/Real.sqrt R₂|≤16*concentrationConstant*σ+δ:=by
    calc
      _ ≤ |m-‖normalizedLower R₂ w f‖|+|‖normalizedLower R₂ w f‖-c/Real.sqrt R₂| := by
        rw [←show m-‖normalizedLower R₂ w f‖+(‖normalizedLower R₂ w f‖-c/Real.sqrt R₂)=m-c/Real.sqrt R₂ by ring]
        exact abs_add_le _ _
      _ ≤ _ := add_le_add (by rw [abs_sub_comm]; exact hdist) hc
  have hh := abs_expMoment_shift p v (fun i=>sq_nonneg _) m c α R₂ u _ 24 hR hα hδ hu hM
  unfold wickWTest
  rw [centered_expGram_norm_sq]
  exact hh.trans_eq (mul_comm _ _)

end
end YangEvenCuts
