import YangEvenCuts.StringComparable
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000

theorem stringLoss_affine (n p a L:ℝ) (hn:0<n) :
    let km:=p*(n-p+1)/n
    let kp:=(p+1)*(n-p)/n
    let Fm:=km-L
    let Fp:=kp-(1-2*a+L)
    (L≤p-(p-1)*a)→(L≤(n-p+1)*a)→
    Fm≥(p-1)*(a-p/n)∧Fp≥(n-p-1)*(p/n-a)∧Fp-Fm=2*(a-p/n):=by
  dsimp only
  intro h1 h2
  constructor
  · have H:p*(n-p+1)/n-p=-(p-1)*p/n:=by field_simp; ring
    calc
      (p-1)*(a-p/n)= (p-1)*a-(p-1)*p/n:=by ring
      _≤p-L-(p-1)*p/n:=by linarith only [h1]
      _=_:=by field_simp <;> ring
  constructor
  · have H:(p+1)*(n-p)/n-1=(n-p-1)*p/n:=by field_simp; ring
    calc
      (n-p-1)*(p/n-a)=(n-p-1)*p/n-(n-p-1)*a:=by ring
      _≤(n-p-1)*p/n+2*a-L:=by nlinarith only [h2]
      _=_:=by field_simp <;> ring
  · field_simp
    <;> ring

theorem stringLoss_compare (n p a Fm Fp:ℝ) (hn:0<n) (hp:1<p) (ht:1<n-p)
    (hm:Fm≥(p-1)*(a-p/n)) (hf:Fp≥(n-p-1)*(p/n-a))
    (hd:Fp-Fm=2*(a-p/n)):
    (n-p-1)/(n-p+1)*Fm≤Fp∧Fp≤(p+1)/(p-1)*Fm:=by
  constructor
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by linarith:0<n-p+1)).mpr
    have H:=congrArg (fun x:ℝ=>(n-p-1)*x) hd
    nlinarith only [hf,H]
  · rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by linarith:0<p-1)).mpr
    have H:=congrArg (fun x:ℝ=>(p-1)*x) hd
    nlinarith only [hm,H]

theorem stringLoss_normalized (n p a Fm Fp:ℝ) (hn:0<n) (hp:1<p) (ht:1<n-p)
    (hm:Fm≥(p-1)*(a-p/n)) (hf:Fp≥(n-p-1)*(p/n-a))
    (hd:Fp-Fm=2*(a-p/n)):
    let Lm:=Fm/(p*(n-p+1)/n)
    let Lp:=Fp/((p+1)*(n-p)/n)
    (p/(p+1))*((n-p-1)/(n-p))*Lm≤Lp∧
      Lp≤(p/(p-1))*((n-p+1)/(n-p))*Lm:=by
  dsimp only
  have H:=stringLoss_compare n p a Fm Fp hn hp ht hm hf hd
  have h1:0<p*(n-p+1)/n:=by positivity [show 0<p by linarith,show 0<n-p+1 by linarith]
  have h2:0<(p+1)*(n-p)/n:=by positivity [show 0<p+1 by linarith,show 0<n-p by linarith]
  have hN0:n≠0:=hn.ne'
  have hp0:p≠0:=by linarith
  have hp1:p+1≠0:=by linarith
  have hp2:p-1≠0:=by linarith
  have ht0:n-p≠0:=by linarith
  have ht1:n-p+1≠0:=by linarith
  constructor
  · have HH:=div_le_div_of_nonneg_right H.1 h2.le
    convert HH using 1
    field_simp [hN0,hp0,hp1,hp2,ht0,ht1]
    <;> ring
  · have HH:=div_le_div_of_nonneg_right H.2 h2.le
    convert HH using 1
    field_simp [hN0,hp0,hp1,hp2,ht0,ht1]
    <;> ring

variable {n:ℕ}
theorem stringLoss_physical (v:Form (2*n) 2) (hv:IsUnit v)
    (p:ℕ) (hp:1<p) (ht:p+1<n) (u:Form (2*n) (2*p)) (hu:IsUnit u):
    let x:=gradeEmbed u
    let Fm:=pairKappa n p-‖twoFormLower v x‖^2
    let Fp:=pairKappa n (p+1)-‖star (twoFormLower v) x‖^2
    let Lm:=Fm/pairKappa n p
    let Lp:=Fp/pairKappa n (p+1)
    ((p:ℝ)/((p:ℝ)+1))*(((n:ℝ)-p-1)/((n:ℝ)-p))*Lm≤Lp∧
    Lp≤((p:ℝ)/((p:ℝ)-1))*(((n:ℝ)-p+1)/((n:ℝ)-p))*Lm:=by
  let x:=gradeEmbed u
  let a:=twoFormOccupation v x/2
  let L:=‖twoFormLower v x‖^2
  have hx:‖x‖^2=1:=by rw [gradeEmbed_norm]; exact hu
  have hc:‖star (twoFormLower v) x‖^2=1-2*a+L:=by unfold a twoFormOccupation L; linarith only [hx]
  have HA:=pairAffine_physical (n:=n) (m:=p) (by omega) (by omega) (by omega) v hv u hu
  have h1:L≤(p:ℝ)-((p:ℝ)-1)*a:=by unfold L a x; linarith only [HA.2.1]
  have h2:L≤((n:ℝ)-p+1)*a:=by unfold L a x; linarith only [HA.1]
  have hn:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hh:=stringLoss_affine (n:ℝ) (p:ℝ) a L hn h1 h2
  have H:=stringLoss_normalized (n:ℝ) (p:ℝ) a _ _ hn
    (by exact_mod_cast hp) (by
      have H:((p+1:ℕ):ℝ)<n:=by exact_mod_cast ht
      push_cast at H
      linarith) hh.1 hh.2.1 hh.2.2
  dsimp only at H ⊢
  unfold pairKappa
  push_cast
  change _≤_∧_≤_
  rw [hc]
  convert H using 2 <;> ring

end YangEvenCuts
