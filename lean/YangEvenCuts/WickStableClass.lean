import YangEvenCuts.WickStableWords

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

noncomputable def wickClassWidth (J m j:ℕ) : ℕ := 6*m*J*(J-j)
noncomputable def wickClassLevel (q J j:ℕ) : ℝ :=
  (q:ℝ)^(1/14:ℝ)*(1-(j:ℝ)/(2*J))
noncomputable def wickClassTheta (q:ℕ) : ℝ := Real.exp (-(q:ℝ)^(1/15:ℝ))

def WickTestClass (q J m j:ℕ) (Tests:Set (WickOp d)) (ξ:Reused.Fk (Fin d)) : Prop :=
  ‖ξ‖=1 ∧ FockDegreeLE (q+wickClassWidth J m j) ξ ∧
  FockDegreeGE (q-wickClassWidth J m j) ξ ∧
  ∀ Q∈Tests,‖Q ξ‖≤Real.exp (wickClassLevel q J j)

theorem wickTestClass_nested {q J m j k:ℕ} (hkj:k≤j)
    (Tests:Set (WickOp d)) (ξ:Reused.Fk (Fin d)) (h:WickTestClass q J m j Tests ξ) :
    WickTestClass q J m k Tests ξ := by
  have hw:wickClassWidth J m j≤wickClassWidth J m k:=
    Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hkj _)
  refine ⟨h.1,FockDegreeLE_mono _ (Nat.add_le_add_left hw _) h.2.1,
    FockDegreeGE_mono _ (Nat.sub_le_sub_left hw _) h.2.2.1,?_⟩
  intro Q hQ
  apply (h.2.2.2 Q hQ).trans
  apply Real.exp_le_exp.mpr
  unfold wickClassLevel
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
  exact sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast hkj) (by positivity)) _

theorem wickClassWidth_step {J m j:ℕ} (hj:1≤j) (hjJ:j≤J) :
    wickClassWidth J m (j-1)=wickClassWidth J m j+2*J*(3*m) := by
  unfold wickClassWidth
  have he:J-(j-1)=J-j+1:=by omega
  rw [he,Nat.mul_add,Nat.mul_one]
  ring

theorem wickClassLevel_step {q J j:ℕ} (hj:1≤j) (hjJ:j≤J) :
    wickClassLevel q J (j-1)-wickClassLevel q J j=(q:ℝ)^(1/14:ℝ)/(2*J) := by
  have hJ:0<(J:ℝ):=by exact_mod_cast (show 0<J by omega)
  unfold wickClassLevel
  rw [Nat.cast_sub hj,Nat.cast_one]
  field_simp
  ring

theorem wickTestClass_stable (b:ℝ) {q J m j:ℕ} (hj:1≤j) (hjJ:j≤J)
    (Tests:Set (WickOp d)) (ξ:Reused.Fk (Fin d)) (hξ:WickTestClass q J m j Tests ξ)
    {ι:Type*} (I:Finset ι) (c:ι→ℂ) (us:ι→List (WickBoundedLetter d J))
    (hl:∀ i∈I,(us i).length≤3*m) (hc:∑ i∈I,‖c i‖≤1)
    (hband:q+wickClassWidth J m (j-1)≤2*q)
    (K:ℝ) (hK:1≤K)
    (hletter:∀ Q∈Tests,∀ (u:WickBoundedLetter d J) (x:Reused.Fk (Fin d)),
       FockDegreeLE (2*q) x → ‖Q (wickFock b (gradeEmbed u.coeff) x)‖≤K*‖Q x‖)
    (hslack:(3*m:ℕ)*Real.log K+(q:ℝ)^(1/15:ℝ)≤wickClassLevel q J (j-1)-wickClassLevel q J j)
    (hn:wickClassTheta q≤‖wickWordAverage b I c us ξ‖) :
    WickTestClass q J m (j-1) Tests
      (((‖wickWordAverage b I c us ξ‖:ℝ):ℂ)⁻¹ • wickWordAverage b I c us ξ) := by
  let x:=wickWordAverage b I c us ξ
  have hx:0<‖x‖:=(Real.exp_pos _).trans_le hn
  have hnorm:‖((‖x‖:ℝ):ℂ)⁻¹‖=‖x‖⁻¹:=by rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have hstep:=wickClassWidth_step (m:=m) hj hjJ
  have hs:=wickWordAverage_support b I c us hl ξ hξ.2.1 hξ.2.2.1
  change WickTestClass q J m (j-1) Tests (((‖x‖:ℝ):ℂ)⁻¹ • x)
  refine ⟨?_,?_,?_,?_⟩
  · rw [norm_smul,hnorm,inv_mul_cancel₀ hx.ne']
  · apply FockDegreeLE_smul
    rw [hstep,←Nat.add_assoc]
    exact hs.1
  · apply FockDegreeGE_smul
    rw [hstep,←Nat.sub_sub]
    exact hs.2
  · intro Q hQ
    rw [map_smul,norm_smul,hnorm]
    have hw:=wickWordAverage_weight b I c us hl hc ξ hξ.2.1
      (by rw [Nat.add_assoc,←hstep]; exact hband) Q K hK (hletter Q hQ)
    have hh:‖Q x‖≤K^(3*m)*Real.exp (wickClassLevel q J j):=
      hw.trans (mul_le_mul_of_nonneg_left (hξ.2.2.2 Q hQ) (by positivity))
    have hKpos:0<K:=by linarith
    have hinv:‖x‖⁻¹≤Real.exp ((q:ℝ)^(1/15:ℝ)):=by
      have hi:=inv_le_inv₀ hx (Real.exp_pos (-(q:ℝ)^(1/15:ℝ))) |>.2 hn
      rwa [←Real.exp_neg,neg_neg] at hi
    calc
      _ ≤ Real.exp ((q:ℝ)^(1/15:ℝ))*(K^(3*m)*Real.exp (wickClassLevel q J j)) :=
        mul_le_mul hinv hh (norm_nonneg _) (by positivity)
      _ = Real.exp ((q:ℝ)^(1/15:ℝ)+(3*m:ℕ)*Real.log K+wickClassLevel q J j) := by
        rw [←Real.exp_log hKpos,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add]
        rw [Real.log_exp]; congr 1 <;> ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end
end YangEvenCuts
