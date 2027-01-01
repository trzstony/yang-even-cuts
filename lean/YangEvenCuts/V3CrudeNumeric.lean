import YangEvenCuts.V3NormalizedWickScale
namespace YangEvenCuts
open scoped BigOperators

theorem v3CrudeScale_sq {q:ℝ} (hq:0≤q) (J a:ℕ):
    (v3CrudeScale q J a)^2=(100*(J:ℝ))^(2*a)*q^(a/2) := by
  unfold v3CrudeScale
  rw [mul_pow,Real.sq_sqrt (by positivity),←pow_mul]
  congr 2; omega

theorem v3_crude_odd_numeric {q:ℝ} (hq:1≤q) {J a:ℕ} (hJ:1≤J)
    (ha:a≤2*J) (ho:Odd a):
    (a:ℝ)*(v3CrudeScale q J (a-1))^2+
      (∑ h∈Finset.Icc 2 a,2*(8*(J:ℝ))^h*(v3CrudeScale q J (a-h))^2)
       ≤(v3CrudeScale q J a)^2 := by
  let D:ℝ:=100*(J:ℝ)
  have hJr:1≤(J:ℝ):=by exact_mod_cast hJ
  have hD:1≤D:=by dsimp [D]; linarith
  have hD8:8*(J:ℝ)≤D:=by dsimp [D]; linarith
  obtain ⟨k,hk⟩:=ho
  have ha0:1≤a:=by omega
  have har:(a:ℝ)≤2*(J:ℝ):=by exact_mod_cast ha
  have hhalf:(a-1)/2=a/2:=by omega
  simp_rw [v3CrudeScale_sq (by linarith : 0≤q),←show D=100*(J:ℝ) from rfl]
  rw [hhalf]
  let F:=D^(2*(a-1))*q^(a/2)
  have hF:0≤F:=by dsimp [F]; positivity
  have hsum:(∑ h∈Finset.Icc 2 a,2*(8*(J:ℝ))^h*(D^(2*(a-h))*q^((a-h)/2)))≤
      (a:ℝ)*(2*F) := by
    calc
      _≤∑ h∈Finset.Icc 2 a,2*F:=by
        apply Finset.sum_le_sum
        intro h hh
        have hmem:=Finset.mem_Icc.mp hh
        have hp:(8*(J:ℝ))^h≤D^h:=pow_le_pow_left₀ (by positivity) hD8 _
        have hpow:D^(h+2*(a-h))≤D^(2*(a-1)):=pow_le_pow_right₀ hD (by omega)
        have hqpow:q^((a-h)/2)≤q^(a/2):=pow_le_pow_right₀ hq (by omega)
        calc
          _≤2*D^h*(D^(2*(a-h))*q^(a/2)):=by gcongr
          _=2*(D^(h+2*(a-h))*q^(a/2)):=by rw [pow_add]; ring
          _≤2*F:=by unfold F; gcongr
      _=(↑(Finset.Icc 2 a).card:ℝ)*(2*F):=by simp
      _≤_:=by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Nat.card_Icc]
        exact_mod_cast (show a+1-2≤a by omega)
  have hsmall:3*(a:ℝ)≤D^2:=by
    dsimp [D]
    nlinarith [mul_nonneg (show 0≤(J:ℝ)-1 by linarith) (show 0≤(J:ℝ) by positivity)]
  change (a:ℝ)*F+_≤D^(2*a)*q^(a/2)
  calc
    _≤(3*(a:ℝ))*F:=by linarith only [hsum]
    _≤D^2*F:=mul_le_mul_of_nonneg_right hsmall hF
    _=_:=by unfold F; rw [←mul_assoc,←pow_add,show 2+2*(a-1)=2*a by omega]

theorem v3_crude_even_numeric {q:ℝ} (hq:1≤q) {J a:ℕ} (hJ:1≤J) (ha:0<a) (he:Even a):
    8*Real.sqrt (q/(a:ℝ))*v3CrudeScale q J (a-1)≤v3CrudeScale q J a := by
  have hp:0<(a:ℝ):=by exact_mod_cast ha
  have hJr:1≤(J:ℝ):=by exact_mod_cast hJ
  have hq0:0≤q:=by linarith
  have har:1≤(a:ℝ):=by exact_mod_cast ha
  obtain ⟨k,hk⟩:=he
  have hh:(a-1)/2+1=a/2:=by omega
  apply le_of_sq_le_sq _ (v3CrudeScale_nonneg hq0 J a)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0≤q/(a:ℝ)),v3CrudeScale_sq hq0,v3CrudeScale_sq hq0]
  have hcoef:(8:ℝ)^2*(q/(a:ℝ))≤(100*(J:ℝ))^2*q:=by
    apply (mul_le_mul_iff_of_pos_right hp).mp
    field_simp
    have h64:(64:ℝ)≤(100*(J:ℝ))^2*(a:ℝ):=by
      calc
        _≤(100*(J:ℝ))^2:=by nlinarith
        _≤_:=le_mul_of_one_le_right (by positivity) har
    nlinarith [mul_le_mul_of_nonneg_right h64 hq0]
  calc
    _≤((100*(J:ℝ))^2*q)*((100*(J:ℝ))^(2*(a-1))*q^((a-1)/2)):=mul_le_mul_of_nonneg_right hcoef (by positivity)
    _=(100*(J:ℝ))^(2*a)*q^(a/2):=by
      rw [show 2*a=2+2*(a-1) by omega,pow_add,←hh,pow_add,pow_one]
      ring

end YangEvenCuts
