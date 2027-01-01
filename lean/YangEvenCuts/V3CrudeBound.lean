import YangEvenCuts.V3CrudeNumeric
import YangEvenCuts.V3EulerCrude
import YangEvenCuts.V3OddGeneric

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}
attribute [local irreducible] wickFock gradeEmbed
set_option maxHeartbeats 1000000

private theorem v3_margin_mono {a k:ℕ} (hk:k≤a) : k*(k+1)≤a*(a+1):=
  Nat.mul_le_mul hk (Nat.add_le_add_right hk 1)

private theorem v3_margin_step {a:ℕ} (ha:0<a): a+(a-1)*((a-1)+1)≤a*(a+1) := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ha.ne'
  simp only [Nat.succ_sub_one]
  nlinarith

private theorem v3_margin_two {a:ℕ} (ha:0<a): 2*a≤a*(a+1):=by
  have h:2≤a+1:=by omega
  calc
    _=a*2:=Nat.mul_comm _ _
    _≤_:=Nat.mul_le_mul_left _ h

/-- §5.2 crude bound, strengthened to all inputs with an induction margin.
The margin pays for using the adjoint on the actual output in the even step. -/
theorem v3_wickFock_crude_margin (b:ℝ) {q J:ℕ} (hq:1≤q) (hJ:1≤J)
    (hb:0≤b) (hb':b≤1) (hd:b^2*(d:ℝ)≤q) :
    ∀ a≤2*J,∀ n:ℕ,n+a*(a+1)≤3*q→∀ v:Form (d+d) a,
      ∀ ξ:Reused.Fk (Fin d),FockDegreeLE n ξ→
      ‖wickFock b (gradeEmbed v) ξ‖≤v3CrudeScale q J a*‖gradeEmbed v‖*‖ξ‖ := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha n hn v ξ hξ
    have hqr:1≤(q:ℝ):=by exact_mod_cast hq
    have hq0:0≤(q:ℝ):=by positivity
    by_cases hz:a=0
    · subst a
      rw [wickFock_zero_norm]
      simp [v3CrudeScale]
    rcases Nat.even_or_odd a with he|ho
    · have hpos:0<a:=by omega
      have htwo:n+2*a≤3*q:=by have :=v3_margin_two hpos; omega
      have hp:∀ x:Reused.Fk (Fin d),FockDegreeLE (n+a) x→∀ w:Form (d+d) (a-1),
        ‖wickFock b (gradeEmbed w) x‖≤v3CrudeScale q J (a-1)*‖gradeEmbed w‖*‖x‖:=by
        intro x hx w
        apply ih (a-1) (by omega) (by omega) (n+a)
        · have :=v3_margin_step hpos
          omega
        · exact hx
      have h:=v3Euler_even_recurrence b q hb hb' hd hpos (3*q) n (by push_cast; rfl) htwo v ξ hξ
        (v3CrudeScale q J (a-1)) (v3CrudeScale_nonneg hq0 _ _) hp
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (v3_crude_even_numeric hqr hJ hpos he) (norm_nonneg _)) (norm_nonneg _))
    · let A:ℕ→ℝ:=fun k=>v3CrudeScale q J k*‖ξ‖
      have hA:∀ k,0≤A k:=fun k=>mul_nonneg (v3CrudeScale_nonneg hq0 _ _) (norm_nonneg _)
      have hp:∀ k<a,∀ w:Form (d+d) k,‖wickFock b (gradeEmbed w) ξ‖≤A k*‖gradeEmbed w‖:=by
        intro k hk w
        have hm:=v3_margin_mono hk.le
        have hh:=ih k hk (hk.le.trans ha) n (by omega) w ξ hξ
        simpa only [A,mul_right_comm] using hh
      have hor:=v3_wickOdd_recurrence b A hA hb hb' ha ho ξ v hp
      have hnum:=v3_crude_odd_numeric hqr hJ ha ho
      have hfact: (a:ℝ)*(A (a-1))^2+∑ h∈Finset.Icc 2 a,2*(8*(J:ℝ))^h*(A (a-h))^2 =
          (((a:ℝ)*(v3CrudeScale q J (a-1))^2+∑ h∈Finset.Icc 2 a,2*(8*(J:ℝ))^h*(v3CrudeScale q J (a-h))^2)*‖ξ‖^2) := by
        simp only [A,mul_pow,add_mul,Finset.sum_mul]
        congr 1
        · ring
        · apply Finset.sum_congr rfl
          intro i _
          ring
      rw [hfact] at hor
      apply le_of_sq_le_sq _ (by positivity [v3CrudeScale_nonneg hq0 J a])
      calc
        _≤_:=le_add_of_nonneg_right (sq_nonneg ‖star (wickFock b (gradeEmbed v)) ξ‖)
        _≤_:=hor
        _≤((v3CrudeScale q J a)^2*‖ξ‖^2)*‖gradeEmbed v‖^2:=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (sq_nonneg _)) (sq_nonneg _)
        _=_:=by ring

theorem v3_wickFock_crude_bound (b:ℝ) {a q J:ℕ} (hq:1≤q) (hJ:1≤J)
    (ha:a≤2*J) (hmargin:(2*J)*(2*J+1)≤q)
    (hb:0≤b) (hb':b≤1) (hd:b^2*(d:ℝ)≤q)
    (v:Form (d+d) a) (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeLE (2*q) ξ) :
    ‖wickFock b (gradeEmbed v) ξ‖≤v3CrudeScale q J a*‖gradeEmbed v‖*‖ξ‖ := by
  apply v3_wickFock_crude_margin b hq hJ hb hb' hd a ha (2*q)
  · have :=v3_margin_mono ha
    omega
  · exact hξ

end
end YangEvenCuts
