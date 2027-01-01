import YangEvenCuts.CoshConjugation
import YangEvenCuts.WeightedBandNorms

/-! Uniform conjugation and weighted operator norm estimates. -/
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

noncomputable def halfCommRate := commDecayRate/2
noncomputable def errorBlockConstant := 4*Real.exp 1*commDecayConstant
noncomputable def errorGlobalConstant :=
  2*errorBlockConstant*(1-Real.exp (-halfCommRate))⁻¹
noncomputable def weightedErrorConstant :=
  2*errorBlockConstant*((halfCommRate/2)⁻¹+2)*(1-Real.exp (-(halfCommRate/2)))⁻¹
noncomputable def weightedLetterConstant :=
  2*(80+3*Real.exp decayRate)*(1-Real.exp (-decayRate))⁻¹

theorem halfCommRate_pos : 0<halfCommRate := by unfold halfCommRate; linarith [commDecayRate_pos]
theorem errorBlockConstant_pos : 0<errorBlockConstant := by unfold errorBlockConstant; have := commDecayConstant_pos; positivity

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem error_block_exp (A:EndOp E) (k j:ℕ) (hk:1≤k) (hj:1≤j)
    (hIter:∀ v:List Bool, ∀ x:E, ‖alIter A v x‖≤2^v.length*‖x‖)
    (b:Bool) (u:ℝ) (hu:0≤u) (hu1:u≤1) (huc:u≤commDecayRate)
    (x:gramBand A j) :
    ‖bandBlock A k j (conjugationError A (alLetter A b) u) x‖≤
      (errorBlockConstant*u)*Real.exp (-halfCommRate*(Nat.dist k j:ℝ))*‖x‖ := by
  let l : ℝ := Nat.dist k j
  have hl : 0≤l := by positivity
  have hh := conjugationError_block_bound A (alLetter A b) k j (by exact_mod_cast hk) (by exact_mod_cast hj)
    (commDecayConstant*Real.exp (-commDecayRate*l)) (by have := commDecayConstant_pos; positivity)
    (fun y => bandD_comm_exp A k j hk hj hIter b y) u hu x
  rw [← natDist_real] at hh
  have hExp : Real.exp (u*(1+l/2))*Real.exp (-commDecayRate*l)≤
      Real.exp 1*Real.exp (-halfCommRate*l) := by
    rw [← Real.exp_add,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold halfCommRate
    nlinarith [mul_nonneg (sub_nonneg.mpr huc) hl]
  refine hh.trans ?_
  change 4*u*Real.exp (u*(1+l/2))*(commDecayConstant*Real.exp (-commDecayRate*l))*‖x‖ ≤ _
  have hp : 0≤4*u*commDecayConstant := by have := commDecayConstant_pos; positivity
  unfold errorBlockConstant
  calc
    _ = (4*u*commDecayConstant)*(Real.exp (u*(1+l/2))*Real.exp (-commDecayRate*l))*‖x‖ := by ring
    _ ≤ (4*u*commDecayConstant)*(Real.exp 1*Real.exp (-halfCommRate*l))*‖x‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hp) (norm_nonneg _)
    _ = _ := by dsimp [l]; ring

theorem error_norm_global (A:EndOp E)
    (hIter:∀ v:List Bool, ∀ x:E, ‖alIter A v x‖≤2^v.length*‖x‖)
    (b:Bool) (u:ℝ) (hu:0≤u) (hu1:u≤1) (huc:u≤commDecayRate) (x:E) :
    ‖conjugationError A (alLetter A b) u x‖≤errorGlobalConstant*u*‖x‖ := by
  have h := band_exp_schur A (conjugationError A (alLetter A b) u) (errorBlockConstant*u)
    halfCommRate (by have := errorBlockConstant_pos; positivity) halfCommRate_pos
    (fun k j hk hj y => error_block_exp A k j (bandSupport_pos A _ hk) (bandSupport_pos A _ hj) hIter b u hu hu1 huc y) x
  unfold errorGlobalConstant
  convert h using 1
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem weighted_error_norm_global (A:EndOp E)
    (hIter:∀ v:List Bool, ∀ x:E, ‖alIter A v x‖≤2^v.length*‖x‖)
    (b:Bool) (u:ℝ) (hu:0≤u) (hu1:u≤1) (huc:u≤commDecayRate) (x:E) :
    ‖(gramDHalf A*conjugationError A (alLetter A b) u*gramDHalfInv A) x‖≤weightedErrorConstant*u*‖x‖ := by
  let e := conjugationError A (alLetter A b) u
  let c := halfCommRate/2
  have hc : 0<c := by dsimp [c]; linarith [halfCommRate_pos]
  have hC : 0≤errorBlockConstant*u := by have := errorBlockConstant_pos; positivity
  have hC' : 0≤errorBlockConstant*u*(c⁻¹+2) := by positivity
  have hb (k j:ℕ) (hk:k∈bandSupport A) (hj:j∈bandSupport A) (y:gramBand A j) :
      ‖bandBlock A k j (gramDHalf A*e*gramDHalfInv A) y‖≤
        (errorBlockConstant*u*(c⁻¹+2))*Real.exp (-c*(Nat.dist k j:ℝ))*‖y‖ := by
    have hk' : (1:ℝ)≤k := by exact_mod_cast bandSupport_pos A _ hk
    have hj' : (1:ℝ)≤j := by exact_mod_cast bandSupport_pos A _ hj
    let l : ℝ := Nat.dist k j
    have h := spectral_sandwich_band_bound A e (fun z => Real.sqrt (Real.sqrt z)) (fun z => (Real.sqrt (Real.sqrt z))⁻¹)
      k j (Real.sqrt (k+1)) (Real.sqrt j)⁻¹ (errorBlockConstant*u*Real.exp (-halfCommRate*l))
      (by positivity) (by positivity) (by positivity)
      (gramDHalf_band_norm A k hk') (gramDHalfInv_band_norm A j hj')
      (fun z => error_block_exp A k j (bandSupport_pos A _ hk) (bandSupport_pos A _ hj) hIter b u hu hu1 huc z) y
    have hr := weighted_ratio_bound k j hk' hj'
    rw [← natDist_real] at hr
    have ha := absorb_linear_exp c l hc (by positivity)
    have he : 2*c=halfCommRate := by dsimp [c]; ring
    rw [he] at ha
    have hratio : Real.sqrt (k+1)*(Real.sqrt j)⁻¹*Real.exp (-halfCommRate*l)≤(c⁻¹+2)*Real.exp (-c*l) :=
      (mul_le_mul_of_nonneg_right hr (Real.exp_nonneg _)).trans ha
    refine h.trans ?_
    calc
      _ = (errorBlockConstant*u)*(Real.sqrt (k+1)*(Real.sqrt j)⁻¹*Real.exp (-halfCommRate*l))*‖y‖ := by ring
      _ ≤ (errorBlockConstant*u)*((c⁻¹+2)*Real.exp (-c*l))*‖y‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hC) (norm_nonneg _)
      _ = _ := by ring
  have hh := band_exp_schur A (gramDHalf A*e*gramDHalfInv A) (errorBlockConstant*u*(c⁻¹+2)) c hC' hc hb x
  unfold weightedErrorConstant
  dsimp [c,e] at hh
  convert hh using 1
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem weighted_letter_norm_global (A:EndOp E)
    (hIter:∀ v:List Bool, ∀ x:E, ‖alIter A v x‖≤2^v.length*‖x‖)
    (b:Bool) (x:E) :
    ‖(gramDHalfInv A*alLetter A b*gramDHalfInv A) x‖≤weightedLetterConstant*‖x‖ := by
  let C := 80+3*Real.exp decayRate
  have hC : 0≤C := by dsimp [C]; positivity
  have hJ (y:E) : ‖alJ A y‖≤‖y‖ := by simpa [alIter] using hIter [] y
  apply band_exp_schur A _ C decayRate hC decayRate_pos _ x
  intro k j hk hj y
  have hk' : (1:ℝ)≤k := by exact_mod_cast bandSupport_pos A _ hk
  have hj' : (1:ℝ)≤j := by exact_mod_cast bandSupport_pos A _ hj
  let l : ℝ := Nat.dist k j
  by_cases hnear : Nat.dist k j≤1
  · have hl : l≤1 := by change (Nat.dist k j:ℝ)≤1; exact_mod_cast hnear
    have hX (z:gramBand A j) : ‖bandBlock A k j (alLetter A b) z‖≤((j:ℝ)+1)*‖z‖ :=
      (bandProj_contract A k _).trans (alLetter_band_norm A j hj' hJ b z z.property)
    have hh := spectral_sandwich_band_bound A (alLetter A b)
      (fun z => (Real.sqrt (Real.sqrt z))⁻¹) (fun z => (Real.sqrt (Real.sqrt z))⁻¹)
      k j (Real.sqrt k)⁻¹ (Real.sqrt j)⁻¹ ((j:ℝ)+1)
      (by positivity) (by positivity) (by positivity)
      (gramDHalfInv_band_norm A k hk') (gramDHalfInv_band_norm A j hj') hX y
    have hr := weighted_letter_near_ratio k j hk' hj' (by rw [← natDist_real]; exact hl)
    have hExp : Real.exp (-decayRate)≤Real.exp (-decayRate*l) :=
      Real.exp_le_exp.mpr (by nlinarith [decayRate_pos])
    have h3 : 3≤C*Real.exp (-decayRate*l) := by
      calc
        3=3*Real.exp decayRate*Real.exp (-decayRate) := by rw [mul_assoc,← Real.exp_add]; simp
        _ ≤ _ := mul_le_mul (by dsimp [C]; linarith) hExp (Real.exp_nonneg _) hC
    exact hh.trans (mul_le_mul_of_nonneg_right (hr.trans h3) (norm_nonneg _))
  · have hd : Nat.dist k j≥2 := by omega
    have hX (z:gramBand A j) : ‖bandBlock A k j (alLetter A b) z‖≤80*Real.exp (-decayRate*l)*‖z‖ := by
      rcases le_total k j with h|h
      · rw [Nat.dist_eq_sub_of_le h] at hd
        have hl' : l=(j:ℝ)-(k:ℝ) := by dsimp [l]; rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h]
        rw [hl']; exact bandBlock_exp_lower A j k (bandSupport_pos A _ hk) (by omega) hIter b z
      · rw [Nat.dist_eq_sub_of_le_right h] at hd
        have hl' : l=(k:ℝ)-(j:ℝ) := by dsimp [l]; rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h]
        rw [hl']; exact bandBlock_exp_upper A j k (bandSupport_pos A _ hj) (by omega) hIter b z
    have hh := spectral_sandwich_band_bound A (alLetter A b)
      (fun z => (Real.sqrt (Real.sqrt z))⁻¹) (fun z => (Real.sqrt (Real.sqrt z))⁻¹)
      k j (Real.sqrt k)⁻¹ (Real.sqrt j)⁻¹ (80*Real.exp (-decayRate*l))
      (by positivity) (by positivity) (by positivity)
      (gramDHalfInv_band_norm A k hk') (gramDHalfInv_band_norm A j hj') hX y
    have hi (a:ℝ) (ha:1≤a) : (Real.sqrt a)⁻¹≤1 := by
      have hh : 1≤Real.sqrt a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha
      exact inv_le_one_of_one_le₀ hh
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    calc
      _ ≤ 1*(80*Real.exp (-decayRate*l))*1 := by gcongr <;> exact hi _ (by assumption)
      _ ≤ _ := by dsimp [C]; nlinarith [Real.exp_nonneg (-decayRate*l),
        mul_nonneg (Real.exp_nonneg decayRate) (Real.exp_nonneg (-decayRate*l))]

end
end YangEvenCuts
