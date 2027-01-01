import YangEvenCuts.WickOddErrorExpect
import YangEvenCuts.WickOddScaleSum

namespace YangEvenCuts
open scoped BigOperators
section
variable {d a q:ℕ}
attribute [local irreducible] wickFock gradeEmbed
set_option maxHeartbeats 800000

theorem wickOdd_refined (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ))
    (b B:ℝ) (hB:(q:ℝ)/4≤B) (hb:0≤b) (hb':b≤1) (ha:a≤2*wickJ q) (ho:Odd a)
    (ξ:Reused.Fk (Fin d)) (v:Form (d+d) a)
    (hprev:∀ k<a,∀ u:Form (d+d) k,‖wickFock b (gradeEmbed u) ξ‖≤wickT B (wickJ q) k*‖gradeEmbed u‖) :
    ‖wickFock b (gradeEmbed v) ξ‖^2+‖star (wickFock b (gradeEmbed v)) ξ‖^2≤
    (∑ t:WickLabel d,‖wickFock b (Reused.ann t (gradeEmbed v)) ξ‖^2)+
      (q:ℝ)^(-(2/5:ℝ))*(wickT B (wickJ q) (a-1))^2*‖gradeEmbed v‖^2 := by
  have hB0:0<B:=by
    have hq0:0<(q:ℝ):=by positivity
    linarith
  have hJ:1≤wickJ q:=(wickStableNumeric hq hlarge).1
  obtain ⟨w,hw'⟩:=wickSharp_grade v
  have hw:=hw'.symm
  have e:=wick_odd_anticommutator b v w ho hw
  have er:=congrArg (fun A:WickOp d=>(wickExpectation ξ A).re) e
  simp only [map_add,Complex.add_re,map_sum,Complex.re_sum,wickExpectation_star_self,wickExpectation_self_star] at er
  have herr:=wickOddError_expect_bound b B hB0 hJ ξ v w ho hprev
  have hcost:=wickOdd_scaled_cost_prev hq hlarge b B hB hb hb' ha ho v w hw
  have hbound:=herr.trans hcost
  rw [map_add] at hbound
  have hre:=Complex.re_le_norm (wickExpectation ξ (wickOddOneInverse b a (gradeEmbed v)+wickOddHigh b v w))
  rw [map_add,Complex.add_re] at hre
  exact er.le.trans (add_le_add_right (hre.trans hbound) _)

theorem wickOdd_induction (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ))
    (b B:ℝ) (hB:(q:ℝ)/4≤B) (hb:0≤b) (hb':b≤1) (ha:a≤2*wickJ q) (ho:Odd a)
    (ξ:Reused.Fk (Fin d)) (v:Form (d+d) a)
    (hprev:∀ k<a,∀ u:Form (d+d) k,‖wickFock b (gradeEmbed u) ξ‖≤wickT B (wickJ q) k*‖gradeEmbed u‖) :
    ‖wickFock b (gradeEmbed v) ξ‖≤wickT B (wickJ q) a*‖gradeEmbed v‖ := by
  let J:=wickJ q
  have hJ:1≤J:=(wickStableNumeric hq hlarge).1
  have hB0:0<B:=by
    have hq0:0<(q:ℝ):=by positivity
    linarith
  have ha0:0<a:=by obtain ⟨k,hk⟩:=ho; omega
  have href:=wickOdd_refined hq hlarge b B hB hb hb' ha ho ξ v hprev
  have hsum:(∑ t:WickLabel d,‖wickFock b (Reused.ann t (gradeEmbed v)) ξ‖^2)≤
      (wickT B J (a-1))^2*(a:ℝ)*‖gradeEmbed v‖^2:=by
    calc
      _ ≤ ∑ t:WickLabel d,(wickT B J (a-1))^2*‖Reused.ann t (gradeEmbed v)‖^2:=by
        apply Finset.sum_le_sum
        intro t _
        obtain ⟨u,hu⟩:=wickAnn_grade_pred v ha0 t
        rw [hu,←mul_pow]
        gcongr
        exact hprev _ (by omega) u
      _ = _:=by rw [←Finset.mul_sum,wickAnn_sum_sq v ha0]; ring
  have ht:wickT B J a=3*(J:ℝ)*wickT B J (a-1):=by
    have hh:=wickDrop_one_odd hB0 hJ ho
    unfold wickDrop at hh
    have hJp:0<(J:ℝ):=by exact_mod_cast (show 0<J by omega)
    have hT:0<wickT B J a:=wickT_pos hB0 hJ a
    have he:wickT B J (a-1)*(3*(J:ℝ))=1*wickT B J a:= (div_eq_div_iff hT.ne' (by positivity)).mp hh
    linear_combination -he
  have hq1:1≤(q:ℝ):=by exact_mod_cast (show 1≤q by omega)
  have he:(q:ℝ)^(-(2/5:ℝ))≤1:=by
    rw [←Real.rpow_zero (q:ℝ)]
    apply Real.rpow_le_rpow_of_exponent_le hq1
    norm_num
  have hn:(a:ℝ)+(q:ℝ)^(-(2/5:ℝ))≤(3*(J:ℝ))^2:=by
    have hj:1≤(J:ℝ):=by exact_mod_cast hJ
    have har:(a:ℝ)≤2*(J:ℝ):=by exact_mod_cast ha
    nlinarith
  apply le_of_sq_le_sq _ (by positivity [wickT_pos hB0 hJ a])
  calc
    _ ≤ (wickT B J (a-1))^2*((a:ℝ)+(q:ℝ)^(-(2/5:ℝ)))*‖gradeEmbed v‖^2:=by
      nlinarith [sq_nonneg ‖star (wickFock b (gradeEmbed v)) ξ‖]
    _ ≤ (wickT B J (a-1))^2*(3*(J:ℝ))^2*‖gradeEmbed v‖^2:=by gcongr
    _ = _:=by rw [ht]; ring

end
end YangEvenCuts
