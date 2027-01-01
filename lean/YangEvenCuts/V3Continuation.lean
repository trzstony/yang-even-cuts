import YangEvenCuts.V3StableEndpoint
import YangEvenCuts.WickContinuation
namespace YangEvenCuts
universe u
open scoped BigOperators
section
variable {d J p q m j:ℕ}
theorem v3Letter_contract_normalized (b:ℝ) (Tests:Set (WickOp d))
    (u:WickBoundedLetter d J) (x:Reused.Fk (Fin d)) (hx:0<‖x‖)
    (hn:V3TestClass p q J m (j-1) Tests (((‖x‖:ℝ):ℂ)⁻¹ • x))
    (hletter:∀ y:Reused.Fk (Fin d),V3TestClass p q J m (j-1) Tests y →
      ‖wickFock b (gradeEmbed u.coeff) y‖≤1) :
    ‖wickFock b (gradeEmbed u.coeff) x‖≤‖x‖ := by
  have hh:=hletter _ hn
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at hh
  have he:‖x‖* (‖x‖⁻¹*‖wickFock b (gradeEmbed u.coeff) x‖)≤‖x‖*1:=
    mul_le_mul_of_nonneg_left hh hx.le
  rwa [←mul_assoc,mul_inv_cancel₀ hx.ne',one_mul,mul_one] at he

attribute [local irreducible] wickFock gradeEmbed wickWordAverage V3TestClass
set_option maxHeartbeats 800000 in
/-- All intermediate continuations are bounded by the maximum of the
initial norm and Kθ. Above θ use class stability; below θ one crude letter
suffices. This is stronger than paying a crude factor for the entire tail. -/
theorem v3Word_continuation_max (b B:ℝ) (Tests:Set (WickOp d)) (ξ:Reused.Fk (Fin d))
    (hξ:V3TestClass p q J m j Tests ξ)
    (hstable:∀ {ι:Type u} (I:Finset ι) (c:ι→ℂ) (us:ι→List (WickBoundedLetter d J)),
      (∀ i∈I,(us i).length≤3*m) → (∑ i∈I,‖c i‖≤1) →
      (∀ i∈I,∀ u∈us i,V3Normalized B u) →
      wickClassTheta p≤‖wickWordAverage b I c us ξ‖ →
      V3TestClass p q J m (j-1) Tests (((‖wickWordAverage b I c us ξ‖:ℝ):ℂ)⁻¹ • wickWordAverage b I c us ξ))
    (K:ℝ) (hK:1≤K)
    (hcrude:∀ (u:WickBoundedLetter d J) (x:Reused.Fk (Fin d)),
      V3Normalized B u→FockDegreeLE (2*q) x→‖wickFock b (gradeEmbed u.coeff) x‖≤K*‖x‖)
    (hband:q+wickClassWidth J m j+2*J*(3*m)≤2*q)
    {ι:Type u} (I:Finset ι) (c:ι→ℂ) (us:ι→List (WickBoundedLetter d J))
    (hc:∑ i∈I,‖c i‖≤1)
    (E:List (WickBoundedLetter d J))
    (hN:∀ i∈I,∀ u∈us i,V3Normalized B u)
    (hNE:∀ u∈E,V3Normalized B u)
    (hl:∀ i∈I,E.length+(us i).length≤3*m)
    (hE:∀ u∈E,∀ y:Reused.Fk (Fin d),V3TestClass p q J m (j-1) Tests y →
      ‖wickFock b (gradeEmbed u.coeff) y‖≤1) :
    ‖wickBoundedWord b E (wickWordAverage b I c us ξ)‖≤
      max ‖wickWordAverage b I c us ξ‖ (K*wickClassTheta p) := by
  have hξup:FockDegreeLE (q+wickClassWidth J m j) ξ := by unfold V3TestClass at hξ; exact hξ.2.1
  have hξlow:FockDegreeGE (q-wickClassWidth J m j) ξ := by unfold V3TestClass at hξ; exact hξ.2.2.1
  induction E with
  | nil => simpa [wickBoundedWord] using (le_max_left ‖wickWordAverage b I c us ξ‖ (K*wickClassTheta p))
  | cons u E ih =>
    have hl':∀ i∈I,E.length+(us i).length≤3*m:=by intro i hi; have hh:=hl i hi; simp only [List.length_cons] at hh; omega
    have hE':∀ w∈E,∀ y:Reused.Fk (Fin d),V3TestClass p q J m (j-1) Tests y →
        ‖wickFock b (gradeEmbed w.coeff) y‖≤1:=fun w hw=>hE w (List.mem_cons_of_mem u hw)
    let x:=wickBoundedWord b E (wickWordAverage b I c us ξ)
    have hx:‖x‖≤max ‖wickWordAverage b I c us ξ‖ (K*wickClassTheta p):=ih (fun w hw=>hNE w (List.mem_cons_of_mem _ hw)) hl' hE'
    have he:x=wickWordAverage b I c (fun i=>E++us i) ξ:=by
      rw [wickWordAverage_prepend,mul_apply_eq_comp]
    rw [wickBoundedWord,mul_apply_eq_comp]
    change ‖wickFock b (gradeEmbed u.coeff) x‖≤_
    by_cases hn:wickClassTheta p≤‖x‖
    · have hn0:0<‖x‖:=(Real.exp_pos _).trans_le hn
      have hlen:∀ i∈I,(E++us i).length≤3*m:=by intro i hi; rw [List.length_append]; exact hl' i hi
      have hn':V3TestClass p q J m (j-1) Tests (((‖x‖:ℝ):ℂ)⁻¹ • x):=by
        have hh:wickClassTheta p≤‖wickWordAverage b I c (fun i=>E++us i) ξ‖:=by rw [←he]; exact hn
        have hNorm:∀ i∈I,∀ w∈E++us i,V3Normalized B w:=by
          intro i hi w hw
          rcases List.mem_append.mp hw with hw|hw
          · exact hNE w (List.mem_cons_of_mem _ hw)
          · exact hN i hi w hw
        have hstable' := @hstable ι I c (fun i=>E++us i) hlen hc hNorm hh
        rw [←he] at hstable'
        exact hstable'
      have hcontract:= @v3Letter_contract_normalized d J p q m j b Tests u x hn0 hn' (hE u (List.mem_cons_self))
      exact hcontract.trans hx
    · have hs:FockDegreeLE (2*q) x:=by
        rw [he]
        have hlen:∀ i∈I,(E++us i).length≤3*m:=by intro i hi; rw [List.length_append]; exact hl' i hi
        exact FockDegreeLE_mono _ hband (wickWordAverage_support b I c (fun i=>E++us i) hlen ξ hξup hξlow).1
      exact (hcrude u x (hNE u List.mem_cons_self) hs).trans ((mul_le_mul_of_nonneg_left (le_of_not_ge hn) (by linarith)).trans (le_max_right _ _))


end
end YangEvenCuts
