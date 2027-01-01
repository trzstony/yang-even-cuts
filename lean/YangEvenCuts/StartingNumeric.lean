import YangEvenCuts.StartingScalarCancellation

namespace YangEvenCuts

noncomputable def startNu (p q l:ℝ) := q*l/((p+q)*(p+l))

theorem startNu_bounds (p q l:ℝ) (hp:0<p) (hpq:p≤q) (hql:q≤l) :
    let ν:=startNu p q l
    1/4≤ν ∧ ν<1 ∧ p/4≤q*min ν (1-ν) ∧ q*min ν (1-ν)≤2*p := by
  let ν:=startNu p q l
  have hq:0<q:=hp.trans_le hpq
  have hl:0<l:=hq.trans_le hql
  have hpl:p≤l:=hpq.trans hql
  have hden:0<(p+q)*(p+l):=by positivity
  have h1:1/2≤q/(p+q):=(le_div_iff₀ (by positivity)).mpr (by linarith)
  have h2:1/2≤l/(p+l):=(le_div_iff₀ (by positivity)).mpr (by linarith)
  have hnu:ν=(q/(p+q))*(l/(p+l)):=by unfold ν startNu; rw [div_mul_div_comm]
  have hnul:1/4≤ν:=by
    rw [hnu]
    nlinarith [mul_le_mul h1 h2 (by norm_num : (0:ℝ)≤1/2) (by positivity : 0≤q/(p+q))]
  have hnu1:ν<1:=(div_lt_one hden).mpr (by nlinarith [mul_pos hp hq,mul_pos hp hl,sq_nonneg p])
  have hqν:p/4≤q*ν:=by nlinarith [mul_le_mul_of_nonneg_left hnul hq.le]
  have hq1:q*(1-ν)=p*(q/(p+q))*((p+q+l)/(p+l)):=by
    unfold ν startNu
    field_simp
    ring
  have hd1:1≤(p+q+l)/(p+l):=(le_div_iff₀ (by positivity)).mpr (by linarith)
  have hd2:(p+q+l)/(p+l)≤2:=(div_le_iff₀ (by positivity)).mpr (by linarith)
  have hqratio:q/(p+q)≤1:=(div_le_one (by positivity)).mpr (by linarith)
  have hqL:p/4≤q*(1-ν):=by
    rw [hq1]
    have hh:=mul_le_mul h1 hd1 (by norm_num : (0:ℝ)≤1) (by positivity : 0≤q/(p+q))
    nlinarith [mul_le_mul_of_nonneg_left hh hp.le]
  have hqU:q*(1-ν)≤2*p:=by
    rw [hq1]
    have hh:=mul_le_mul hqratio hd2 (by positivity : 0≤(p+q+l)/(p+l)) (by norm_num : (0:ℝ)≤1)
    nlinarith [mul_le_mul_of_nonneg_left hh hp.le]
  refine ⟨hnul,hnu1,?_,?_⟩
  · by_cases h:ν≤1-ν
    · rw [min_eq_left h]; exact hqν
    · rw [min_eq_right (le_of_not_ge h)]; exact hqL
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hq.le).trans hqU

theorem startingAngle_at_one_eq_nu (r s t:ℕ) (hr:0<r) (hs:0<s) (ht:0<t) :
    let n:=r+s+t
    startingAngleParameter (slotFraction n s) (slotFraction n t) 1 ^2=startNu (2*r) (2*s) (2*t) := by
  let n:=r+s+t
  let b:=slotFraction n s
  let c:=slotFraction n t
  have hn:0<n:=by unfold n; omega
  have ha:=slotFraction_pos n r hr hn
  have hb:=slotFraction_pos n s hs hn
  have hc:=slotFraction_pos n t ht hn
  have he:=slotFraction_sum r s t hn
  have hb1:b<1:=by change _ at he; dsimp [b,c,n] at *; linarith
  have hc1:c<1:=by dsimp [b,c,n] at *; linarith
  change startingAngleParameter b c 1 ^2=_
  rw [startingAngleParameter_sq b c 1 hb hc hb1 hc1]
  unfold b c n slotFraction startNu
  push_cast
  field_simp [show (r:ℝ)+s≠0 by positivity,show (r:ℝ)+t≠0 by positivity]
  ring
  field_simp [show (r:ℝ)+t≠0 by positivity] <;> ring

end YangEvenCuts
