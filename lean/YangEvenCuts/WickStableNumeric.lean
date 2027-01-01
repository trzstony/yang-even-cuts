import YangEvenCuts.WickStableClass

namespace YangEvenCuts

noncomputable def wickJ (q:ℕ) : ℕ := ⌊(q:ℝ)^(1/1000:ℝ)⌋₊
noncomputable def wickM (q:ℕ) : ℕ := ⌊(q:ℝ)^(1/20:ℝ)⌋₊
noncomputable def wickStableK (q J:ℕ) : ℝ := Real.exp (100*(J:ℝ)*Real.log q)

theorem wickStableK_ge_one {q J:ℕ} (hq:1≤q) : 1≤wickStableK q J := by
  unfold wickStableK
  exact Real.one_le_exp (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hq)))

theorem wickStableNumeric {q:ℕ} (hq:2≤q)
    (hlarge:600002≤(q:ℝ)^(1/1000:ℝ)) :
    1≤wickJ q ∧ 2*wickJ q≤q ∧
    (∀ j, wickClassWidth (wickJ q) (wickM q) j≤q) ∧
    (∀ j,1≤j→j≤wickJ q→
      (3*wickM q:ℕ)*Real.log (wickStableK q (wickJ q))+(q:ℝ)^(1/15:ℝ)≤
        wickClassLevel q (wickJ q) (j-1)-wickClassLevel q (wickJ q) j) := by
  let x:ℝ:=q
  let J:=wickJ q
  let m:=wickM q
  have hx:1≤x:=by dsimp [x]; exact_mod_cast (show 1≤q by omega)
  have hx0:0<x:=by linarith
  have hJ:(J:ℝ)≤x^(1/1000:ℝ):=Nat.floor_le (Real.rpow_nonneg (by positivity) _)
  have hm:(m:ℝ)≤x^(1/20:ℝ):=Nat.floor_le (Real.rpow_nonneg (by positivity) _)
  have hJ0:1≤J:=Nat.le_floor (by simpa using (show (1:ℝ)≤x^(1/1000:ℝ) by linarith))
  have hjpos:0<(J:ℝ):=by exact_mod_cast (show 0<J by omega)
  have hpow (a c:ℝ) (h:a≤c):x^a≤x^c:=Real.rpow_le_rpow_of_exponent_le hx h
  have hlog:Real.log x≤1000*x^(1/1000:ℝ):=by
    have :=Real.log_le_rpow_div (show 0≤x by positivity) (show (0:ℝ)<1/1000 by norm_num)
    linarith
  have hlog0:0≤Real.log x:=Real.log_nonneg hx
  have h6:6≤x^(1/1000:ℝ):=by linarith
  have hwidth:6*(m:ℝ)*(J:ℝ)^2≤x := by
    calc
      _ ≤ 6*x^(1/20:ℝ)*(x^(1/1000:ℝ))^(2:ℕ) := by
        gcongr
      _ = 6*x^(52/1000:ℝ) := by rw [pow_two,←Real.rpow_add hx0]; rw [mul_assoc,←Real.rpow_add hx0]; norm_num
      _ ≤ x^(1/1000:ℝ)*x^(52/1000:ℝ) := by gcongr
      _ = x^(53/1000:ℝ) := by rw [←Real.rpow_add hx0]; norm_num
      _ ≤ x^1 := hpow _ _ (by norm_num)
      _ = x := Real.rpow_one _
  have hJq:2*J≤q:=by
    have hh:2*(J:ℝ)≤x := calc
      _ ≤ 2*x^(1/1000:ℝ) := by gcongr
      _ ≤ x^(1/1000:ℝ)*x^(1/1000:ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = x^(2/1000:ℝ) := by rw [←Real.rpow_add hx0]; norm_num
      _ ≤ x^1 := hpow _ _ (by norm_num)
      _ = x := Real.rpow_one _
    dsimp [x] at hh
    exact_mod_cast hh
  refine ⟨hJ0,hJq,?_,?_⟩
  · intro j
    have hh:wickClassWidth J m j≤6*m*J*J:=Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    apply hh.trans
    have ht:6*(m:ℝ)*(J:ℝ)*(J:ℝ)≤x:=by linear_combination hwidth
    dsimp [x] at ht
    exact_mod_cast ht
  · intro j hj hjJ
    rw [wickClassLevel_step hj hjJ,wickStableK,Real.log_exp]
    push_cast
    apply (le_div_iff₀ (show 0<2*(J:ℝ) by positivity)).mpr
    have h₁:600*(m:ℝ)*(J:ℝ)^2*Real.log x≤600000*x^(53/1000:ℝ):=by
      calc
        _ ≤ 600*x^(1/20:ℝ)*(x^(1/1000:ℝ))^(2:ℕ)*(1000*x^(1/1000:ℝ)) := by
          gcongr
        _ = _ := by
          rw [pow_two,←Real.rpow_add hx0]
          have he : x^(1/20:ℝ)*x^(1/1000+1/1000:ℝ)*x^(1/1000:ℝ)=x^(53/1000:ℝ):=by
            rw [←Real.rpow_add hx0,←Real.rpow_add hx0]; norm_num
          rw [←he]; ring
    have h₂:2*(J:ℝ)*x^(1/15:ℝ)≤2*x^(1/1000+1/15:ℝ):=by
      rw [Real.rpow_add hx0]
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ (by norm_num)) (by positivity)
    have h₃:600000*x^(53/1000:ℝ)+2*x^(1/1000+1/15:ℝ)≤x^(1/14:ℝ):=by
      calc
        _ ≤ 600000*x^(1/14-1/1000:ℝ)+2*x^(1/14-1/1000:ℝ) := by gcongr <;> norm_num
        _ = 600002*x^(1/14-1/1000:ℝ) := by ring
        _ ≤ x^(1/1000:ℝ)*x^(1/14-1/1000:ℝ) := by gcongr
        _ = x^(1/14:ℝ) := by rw [←Real.rpow_add hx0]; norm_num
    change (3*(m:ℝ)*(100*(J:ℝ)*Real.log x)+x^(1/15:ℝ))*(2*(J:ℝ))≤x^(1/14:ℝ)
    calc
      _ = 600*(m:ℝ)*(J:ℝ)^2*Real.log x+2*(J:ℝ)*x^(1/15:ℝ) := by ring
      _ ≤ _ := (add_le_add h₁ h₂).trans h₃

end YangEvenCuts
