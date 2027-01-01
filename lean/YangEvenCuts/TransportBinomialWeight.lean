import YangEvenCuts.TransportMultinomialLog
import YangEvenCuts.EnvelopeFractionWeights
import YangEvenCuts.FlatCounting
namespace YangEvenCuts
set_option maxHeartbeats 350000

noncomputable def transportBinomWeight (n h:ℕ) (a:ℝ):ℝ:=
  Real.sqrt ((n.choose h:ℝ)*a^h*(1-a)^(n-h))

theorem transport_binomial_weight_cancel (n h:ℕ) (hh:h≤n) (a:ℝ) (ha:0<a) (ha1:a<1):
    transportBinomWeight n h a*(fractionV a)^(2*h)/(Real.sqrt (1-a))^n=
      Real.sqrt (n.choose h:ℝ)*a^h:=by
  have hNA:0<1-a:=by linarith
  have hs:0<Real.sqrt (1-a):=Real.sqrt_pos.2 hNA
  have hv:=fractionV_pos a ha ha1
  have hsq:(transportBinomWeight n h a*(fractionV a)^(2*h)/(Real.sqrt (1-a))^n)^2=
    (Real.sqrt (n.choose h:ℝ)*a^h)^2:=by
    unfold transportBinomWeight
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity),←pow_mul,show 2*h*2=4*h by omega,pow_mul,
      fractionV_four a ha ha1, mul_pow,mul_pow,Real.sq_sqrt (by positivity),←pow_mul,
      show n*2=2*n by omega,pow_mul,Real.sq_sqrt hNA.le]
    rw [show (1-a)^n=(1-a)^h*(1-a)^(n-h) by rw [←pow_add,show h+(n-h)=n by omega]]
    field_simp
    <;> ring
  apply le_antisymm
  · exact le_of_sq_le_sq hsq.le (by positivity)
  · exact le_of_sq_le_sq hsq.ge (by unfold transportBinomWeight; positivity)

theorem transport_yang_choose_cancel (h i j:ℕ):
    Real.sqrt (yang h i j)*Real.sqrt ((h+i+j).choose h:ℝ)*
      Real.sqrt ((h+i+j).choose i:ℝ)*Real.sqrt ((h+i+j).choose j:ℝ)=
      ((h+i+j).factorial:ℝ)/(h.factorial*i.factorial*j.factorial:ℝ):=by
  have hcount:=flat_count_constant h i j
  have hm:0<((h+i+j).choose h:ℝ)*((h+i+j).choose i:ℝ)*((h+i+j).choose j:ℝ):=by
    have hh:0<(h+i+j).choose h:=Nat.choose_pos (by omega)
    have hi:0<(h+i+j).choose i:=Nat.choose_pos (by omega)
    have hj:0<(h+i+j).choose j:=Nat.choose_pos (by omega)
    positivity
  have he:= (div_eq_iff hm.ne').mp hcount
  have hsq:(Real.sqrt (yang h i j)*Real.sqrt ((h+i+j).choose h:ℝ)*
      Real.sqrt ((h+i+j).choose i:ℝ)*Real.sqrt ((h+i+j).choose j:ℝ))^2=
      (((h+i+j).factorial:ℝ)/(h.factorial*i.factorial*j.factorial:ℝ))^2:=by
    simp only [mul_pow, Real.sq_sqrt (yang_pos h i j).le,Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [partitionCount_factorial] at he
    linarith only [he]
  exact le_antisymm (le_of_sq_le_sq hsq.le (by positivity)) (le_of_sq_le_sq hsq.ge (by positivity))

theorem transport_volume_weight_cancel (r s t h i j:ℕ) (hr:0<r) (hs:0<s) (ht:0<t)
    (he:r+s+t=h+i+j):
    let n:=r+s+t
    let a:ℝ:=(r:ℝ)/n
    let b:ℝ:=(s:ℝ)/n
    let c:ℝ:=(t:ℝ)/n
    Real.sqrt (yang h i j)*
      (transportBinomWeight n h a*(fractionV a)^(2*h)/(Real.sqrt (1-a))^n)*
      (transportBinomWeight n i b*(fractionV b)^(2*i)/(Real.sqrt (1-b))^n)*
      (transportBinomWeight n j c*(fractionV c)^(2*j)/(Real.sqrt (1-c))^n)=
      transportMultinomialMass r s t h i j:=by
  dsimp only
  let n:=r+s+t
  let a:ℝ:=(r:ℝ)/n
  let b:ℝ:=(s:ℝ)/n
  let c:ℝ:=(t:ℝ)/n
  have hn:0<(n:ℝ):=by unfold n; positivity
  have ha:0<a:=by unfold a; positivity
  have hb:0<b:=by unfold b; positivity
  have hc:0<c:=by unfold c; positivity
  have ha1:a<1:=by
    unfold a
    apply (div_lt_iff₀ hn).2
    rw [one_mul]
    exact_mod_cast (show r<n by omega)
  have hb1:b<1:=by
    unfold b
    apply (div_lt_iff₀ hn).2
    rw [one_mul]
    exact_mod_cast (show s<n by omega)
  have hc1:c<1:=by
    unfold c
    apply (div_lt_iff₀ hn).2
    rw [one_mul]
    exact_mod_cast (show t<n by omega)
  rw [transport_binomial_weight_cancel n h (by omega) a ha ha1,
    transport_binomial_weight_cancel n i (by omega) b hb hb1,
    transport_binomial_weight_cancel n j (by omega) c hc hc1]
  have H:=transport_yang_choose_cancel h i j
  rw [←he] at H
  change Real.sqrt (yang h i j)*(Real.sqrt (n.choose h:ℝ)*a^h)*
    (Real.sqrt (n.choose i:ℝ)*b^i)*(Real.sqrt (n.choose j:ℝ)*c^j)=_
  rw [show Real.sqrt (yang h i j)*(Real.sqrt (n.choose h:ℝ)*a^h)*
    (Real.sqrt (n.choose i:ℝ)*b^i)*(Real.sqrt (n.choose j:ℝ)*c^j)=
    (Real.sqrt (yang h i j)*Real.sqrt (n.choose h:ℝ)*Real.sqrt (n.choose i:ℝ)*Real.sqrt (n.choose j:ℝ))*
      a^h*b^i*c^j by ring,H]
  rfl
end YangEvenCuts
