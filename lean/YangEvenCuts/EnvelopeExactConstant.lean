import YangEvenCuts.EnvelopeFractionWeights

namespace YangEvenCuts

theorem weightedEnvelope_nat_ratio (r s t:ℕ) (hr:0<r) (hs:0<s) (ht:0<t) :
    weightedEnvelope r s t =
      ((r+s:ℝ)^(r+s)*(r+t:ℝ)^(r+t)*(s+t:ℝ)^(s+t))/
        ((r:ℝ)^r*(s:ℝ)^s*(t:ℝ)^t*(r+s+t:ℝ)^(r+s+t)) := by
  have hr':0<(r:ℝ):=by positivity
  have hs':0<(s:ℝ):=by positivity
  have ht':0<(t:ℝ):=by positivity
  refine Real.log_injOn_pos (Set.mem_Ioi.mpr (weightedEnvelope_pos _ _ _)) (Set.mem_Ioi.mpr ?_) ?_
  · positivity
  unfold weightedEnvelope
  rw [Real.log_exp,Real.log_div (by positivity) (by positivity)]
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow,Nat.cast_add]
  unfold logEnvelope xlogx
  ring

noncomputable def slotFraction (n r:ℕ):ℝ := (r:ℝ)/n

theorem slotFraction_pos (n r:ℕ) (hr:0<r) (hn:0<n) : 0<slotFraction n r:=by unfold slotFraction; positivity

theorem slotFraction_sum (r s t:ℕ) (hn:0<r+s+t) :
    slotFraction (r+s+t) r+slotFraction (r+s+t) s+slotFraction (r+s+t) t=1 := by
  unfold slotFraction
  push_cast
  have hn' : 0<(r:ℝ)+s+t := by exact_mod_cast hn
  field_simp [hn'.ne']

theorem fractionConstant_eq_envelope (r s t:ℕ) (hr:0<r) (hs:0<s) (ht:0<t) :
    let a:=slotFraction (r+s+t) r
    let b:=slotFraction (r+s+t) s
    let c:=slotFraction (r+s+t) t
    let u:=fractionU a b c
    let v:=fractionU₂ a b c
    (dilationG u)^(2*(r+s+t)) =
      (weightedA u v)^(4*r)*(weightedB u v)^(4*s)*weightedEnvelope r s t := by
  let n:=r+s+t
  let a:=slotFraction n r
  let b:=slotFraction n s
  let c:=slotFraction n t
  let u:=fractionU a b c
  let v:=fractionU₂ a b c
  have ha:0<a:=slotFraction_pos n r hr (by unfold n; omega)
  have hb:0<b:=slotFraction_pos n s hs (by unfold n; omega)
  have hc:0<c:=slotFraction_pos n t ht (by unfold n; omega)
  have he:a+b+c=1:=slotFraction_sum r s t (by omega)
  have ha1:a<1:=by linarith
  have hb1:b<1:=by linarith
  have hc1:c<1:=by linarith
  have hweights:=fractionWeights_exact a b c ha hb hc he
  change 0<u ∧ 0<v ∧ u*v<1 ∧ (dilationG u)^2=(1-a)*(1-b)/c ∧
    weightedA u v=fractionV a/fractionV c ∧ weightedB u v=fractionV b/fractionV c at hweights
  have hg:(dilationG u)^2=((r:ℝ)+t)*((s:ℝ)+t)/((r+s+t:ℝ)*t) := by
    rw [hweights.2.2.2.1]
    unfold a b c n slotFraction
    push_cast
    field_simp
    ring
  have hA:(weightedA u v)^4=(r:ℝ)*(s+t:ℝ)/((t:ℝ)*(r+s:ℝ)) := by
    rw [hweights.2.2.2.2.1,div_pow,fractionV_four a ha ha1,fractionV_four c hc hc1]
    unfold a c n slotFraction
    push_cast
    field_simp [show (r:ℝ)+s≠0 by positivity]
    ring
  have hB:(weightedB u v)^4=(s:ℝ)*(r+t:ℝ)/((t:ℝ)*(r+s:ℝ)) := by
    rw [hweights.2.2.2.2.2,div_pow,fractionV_four b hb hb1,fractionV_four c hc hc1]
    unfold b c n slotFraction
    push_cast
    field_simp [show (r:ℝ)+s≠0 by positivity]
    ring
  change (dilationG u)^(2*(r+s+t)) =
      (weightedA u v)^(4*r)*(weightedB u v)^(4*s)*weightedEnvelope r s t
  rw [pow_mul,pow_mul,pow_mul,hg,hA,hB,weightedEnvelope_nat_ratio r s t hr hs ht]
  simp only [mul_pow,div_pow,pow_add]
  field_simp <;> ring

end YangEvenCuts
