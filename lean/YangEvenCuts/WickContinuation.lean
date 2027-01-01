import YangEvenCuts.WickStableEndpoint

namespace YangEvenCuts
universe u
open scoped BigOperators
section
variable {d J q m j:ℕ}

theorem wickBoundedWord_append (b:ℝ) (E F:List (WickBoundedLetter d J)) :
    wickBoundedWord b (E++F)=wickBoundedWord b E*wickBoundedWord b F := by
  induction E with
  | nil => simp [wickBoundedWord]
  | cons u E ih => rw [List.cons_append,wickBoundedWord,ih,wickBoundedWord,mul_assoc]

theorem wickWordAverage_prepend (b:ℝ) (E:List (WickBoundedLetter d J))
    {ι:Type u} (I:Finset ι) (c:ι→ℂ) (us:ι→List (WickBoundedLetter d J)) :
    wickWordAverage b I c (fun i=>E++us i)=wickBoundedWord b E*wickWordAverage b I c us := by
  simp only [wickWordAverage,Finset.mul_sum,wickBoundedWord_append,mul_smul_comm]

/-- A letter contracts any nonzero vector whose normalization lies in the
previous class. The normalization is the same one as in the stability lemma. -/
theorem wickLetter_contract_normalized (b:ℝ) (Tests:Set (WickOp d))
    (u:WickBoundedLetter d J) (x:Reused.Fk (Fin d)) (hx:0<‖x‖)
    (hn:WickTestClass q J m (j-1) Tests (((‖x‖:ℝ):ℂ)⁻¹ • x))
    (hletter:∀ y:Reused.Fk (Fin d),WickTestClass q J m (j-1) Tests y →
      ‖wickFock b (gradeEmbed u.coeff) y‖≤1) :
    ‖wickFock b (gradeEmbed u.coeff) x‖≤‖x‖ := by
  have hh:=hletter _ hn
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at hh
  have he:‖x‖* (‖x‖⁻¹*‖wickFock b (gradeEmbed u.coeff) x‖)≤‖x‖*1:=
    mul_le_mul_of_nonneg_left hh hx.le
  rwa [←mul_assoc,mul_inv_cancel₀ hx.ne',one_mul,mul_one] at he

attribute [local irreducible] wickFock gradeEmbed wickWordAverage WickTestClass
set_option maxHeartbeats 800000 in
/-- All intermediate continuations are bounded by the maximum of the
initial norm and Kθ. Above θ use class stability; below θ one crude letter
suffices. This is stronger than paying a crude factor for the entire tail. -/
theorem wickWord_continuation_max (b:ℝ) (Tests:Set (WickOp d)) (ξ:Reused.Fk (Fin d))
    (hξ:WickTestClass q J m j Tests ξ)
    (hstable:∀ {ι:Type u} (I:Finset ι) (c:ι→ℂ) (us:ι→List (WickBoundedLetter d J)),
      (∀ i∈I,(us i).length≤3*m) → (∑ i∈I,‖c i‖≤1) →
      wickClassTheta q≤‖wickWordAverage b I c us ξ‖ →
      WickTestClass q J m (j-1) Tests (((‖wickWordAverage b I c us ξ‖:ℝ):ℂ)⁻¹ • wickWordAverage b I c us ξ))
    (K:ℝ) (hK:1≤K)
    (hcrude:∀ (u:WickBoundedLetter d J) (x:Reused.Fk (Fin d)),
      FockDegreeLE (2*q) x→‖wickFock b (gradeEmbed u.coeff) x‖≤K*‖x‖)
    (hband:q+wickClassWidth J m j+2*J*(3*m)≤2*q)
    {ι:Type u} (I:Finset ι) (c:ι→ℂ) (us:ι→List (WickBoundedLetter d J))
    (hc:∑ i∈I,‖c i‖≤1)
    (E:List (WickBoundedLetter d J))
    (hl:∀ i∈I,E.length+(us i).length≤3*m)
    (hE:∀ u∈E,∀ y:Reused.Fk (Fin d),WickTestClass q J m (j-1) Tests y →
      ‖wickFock b (gradeEmbed u.coeff) y‖≤1) :
    ‖wickBoundedWord b E (wickWordAverage b I c us ξ)‖≤
      max ‖wickWordAverage b I c us ξ‖ (K*wickClassTheta q) := by
  have hξup:FockDegreeLE (q+wickClassWidth J m j) ξ := by unfold WickTestClass at hξ; exact hξ.2.1
  have hξlow:FockDegreeGE (q-wickClassWidth J m j) ξ := by unfold WickTestClass at hξ; exact hξ.2.2.1
  induction E with
  | nil => simpa [wickBoundedWord] using (le_max_left ‖wickWordAverage b I c us ξ‖ (K*wickClassTheta q))
  | cons u E ih =>
    have hl':∀ i∈I,E.length+(us i).length≤3*m:=by intro i hi; have hh:=hl i hi; simp only [List.length_cons] at hh; omega
    have hE':∀ w∈E,∀ y:Reused.Fk (Fin d),WickTestClass q J m (j-1) Tests y →
        ‖wickFock b (gradeEmbed w.coeff) y‖≤1:=fun w hw=>hE w (List.mem_cons_of_mem u hw)
    let x:=wickBoundedWord b E (wickWordAverage b I c us ξ)
    have hx:‖x‖≤max ‖wickWordAverage b I c us ξ‖ (K*wickClassTheta q):=ih hl' hE'
    have he:x=wickWordAverage b I c (fun i=>E++us i) ξ:=by
      rw [wickWordAverage_prepend,mul_apply_eq_comp]
    rw [wickBoundedWord,mul_apply_eq_comp]
    change ‖wickFock b (gradeEmbed u.coeff) x‖≤_
    by_cases hn:wickClassTheta q≤‖x‖
    · have hn0:0<‖x‖:=(Real.exp_pos _).trans_le hn
      have hlen:∀ i∈I,(E++us i).length≤3*m:=by intro i hi; rw [List.length_append]; exact hl' i hi
      have hn':WickTestClass q J m (j-1) Tests (((‖x‖:ℝ):ℂ)⁻¹ • x):=by
        have hh:wickClassTheta q≤‖wickWordAverage b I c (fun i=>E++us i) ξ‖:=by rw [←he]; exact hn
        have hstable' := @hstable ι I c (fun i=>E++us i) hlen hc hh
        rw [←he] at hstable'
        exact hstable'
      have hcontract:= @wickLetter_contract_normalized d J q m j b Tests u x hn0 hn' (hE u (List.mem_cons_self))
      exact hcontract.trans hx
    · have hs:FockDegreeLE (2*q) x:=by
        rw [he]
        have hlen:∀ i∈I,(E++us i).length≤3*m:=by intro i hi; rw [List.length_append]; exact hl' i hi
        exact FockDegreeLE_mono _ hband (wickWordAverage_support b I c (fun i=>E++us i) hlen ξ hξup hξlow).1
      exact (hcrude u x hs).trans ((mul_le_mul_of_nonneg_left (le_of_not_ge hn) (by linarith)).trans (le_max_right _ _))

end
end YangEvenCuts
