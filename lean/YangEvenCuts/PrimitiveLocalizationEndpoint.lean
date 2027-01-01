import YangEvenCuts.PrimitiveLocalizationNumeric

namespace YangEvenCuts
open scoped BigOperators

theorem primitive_correlation_at_angle (f:Form d q) (hf:normSq f=1)
    (p L t:ℝ) (hp:1000000≤p) (hpq:p≤q) (hd:2*q≤d)
    (hB:20000*Real.exp 4≤Real.log (p+2)) (hL:Real.log (p+2)^3≤L) (hLp:L≤p^((1:ℝ)/3))
    (ht:0≤t) (ht1:t≤1)
    (hμ:Real.exp (-4)*L≤(q:ℝ)*t) (hμ2:(q:ℝ)*t≤2*L)
    (hret:Real.exp (-160*Real.log (p+2)^2)≤startingReturn f t) :
    ∃ i:ℕ,i≤q ∧ Real.exp (-4)*L/8≤(i:ℝ) ∧ (i:ℝ)≤3*L ∧
      Real.exp (-200*Real.log (p+2)^2)≤primitiveE f i := by
  let B:=Real.log (p+2)
  let δ:=Real.exp (-160*B^2)
  let μ:ℝ:=(q:ℝ)*t
  have hq:0<q:=by exact_mod_cast (show 0<(q:ℝ) by linarith)
  have hqd:q≤d:=by omega
  have hδ:0<δ:=Real.exp_pos _
  have htail:=primitive_first_tail_numeric p L μ hp hB hL hLp hμ hμ2
  obtain ⟨j,hjq,hjlo,hjhi,hjret⟩:=primitive_first_localize f hf hqd t δ ht ht1 hδ hret (by simpa only [μ,δ,B,neg_mul] using htail)
  have hbt:=particleFraction_le_half d q hq hd
  have htail2:=primitive_second_tail_numeric p (q:ℝ) L μ (j:ℝ) hp hpq hB hL hLp hμ hμ2 hjlo hjhi (particleFraction d q) hbt
  have hj4:4*j≤q:=by
    exact_mod_cast (show 4*(j:ℝ)≤q by linarith [htail2.1,show 0≤(j:ℝ) by positivity])
  obtain ⟨i,hij,hilo,hiret⟩:=primitive_second_localize f hf hq hd j hj4 (δ/4) (by positivity) hjret (by
    convert htail2.2 using 1 <;> ring)
  have hB0:1≤B:=by linarith [Real.one_le_exp (by norm_num:0≤(4:ℝ))]
  have h16:16≤Real.exp (40*B^2):=by
    linarith [Real.add_one_le_exp (40*B^2),sq_nonneg (B-1)]
  have he:Real.exp (-200*B^2)≤δ/4/4:=by
    unfold δ
    apply (le_div_iff₀ (by norm_num:0<(4:ℝ))).mpr
    apply (le_div_iff₀ (by norm_num:0<(4:ℝ))).mpr
    have hh:=mul_le_mul_of_nonneg_right h16 (Real.exp_pos (-200*B^2)).le
    rw [← Real.exp_add,show 40*B^2+ -200*B^2= -160*B^2 by ring] at hh
    nlinarith
  refine ⟨i,hij.trans hjq,?_,?_,he.trans hiret⟩
  · have hhalf:1/2≤1-particleFraction d q:=by linarith
    have hh:=mul_le_mul_of_nonneg_left hhalf (show 0≤(j:ℝ) by positivity)
    nlinarith
  · have hi':(i:ℝ)≤j:=by exact_mod_cast hij
    linarith

theorem primitive_correlation_maximizing_triple {r s t:ℕ}
    (hr:1000000≤2*r) (hrs:r≤s) (hst:s≤t)
    (hB:20000*Real.exp 4≤Real.log (2*(r:ℝ)+2))
    (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s))
    (z:HilbertForm (2*(r+s+t)) (2*t)) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=
      (maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):ℂ))
    (L:ℝ) (hL:Real.log (2*(r:ℝ)+2)^3≤L) (hLp:L≤(2*(r:ℝ))^((1:ℝ)/3)) :
    ∃ i:ℕ,i≤2*s ∧ Real.exp (-4)*L/8≤(i:ℝ) ∧ (i:ℝ)≤3*L ∧
      Real.exp (-200*Real.log (2*(r:ℝ)+2)^2)≤primitiveE (WithLp.ofLp y) i := by
  have hr4:4≤r:=by omega
  obtain ⟨φ,hφ,hφπ,hret,hwin₁,hwin₂⟩:=smallAngle_maximizing_triple_range hr4 hrs hst x y z hx hy hz he L hL hLp
  have hf:normSq (WithLp.ofLp y)=1:=by rw [← hilbertForm_normSq,hy,one_pow]
  have hp:(1000000:ℝ)≤2*(r:ℝ):=by exact_mod_cast hr
  have hqp:2*(r:ℝ)≤((2*s:ℕ):ℝ):=by push_cast; exact_mod_cast Nat.mul_le_mul_left 2 hrs
  have hd:2*(2*s)≤2*(r+s+t):=by omega
  have ht:0≤Real.sin φ^2:=sq_nonneg _
  have ht1:Real.sin φ^2≤1:=by nlinarith [Real.sin_sq_add_cos_sq φ,sq_nonneg (Real.cos φ)]
  exact primitive_correlation_at_angle (WithLp.ofLp y) hf (2*(r:ℝ)) L (Real.sin φ^2) hp hqp hd hB hL hLp ht ht1
    (by simpa using hwin₁) (by simpa using hwin₂) hret

end YangEvenCuts
