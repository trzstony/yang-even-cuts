import YangEvenCuts.SubsetTangentPower
import YangEvenCuts.PairAffineCreation
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 850000
variable {n:ℕ}

theorem string_creation_power (v:Form (2*n) 2) (p:ℕ):
    star (twoFormLower v) (subsetPowerF v p)=subsetPowerF v (p+1):=by
  rw [subsetPowerF_succ,subsetPowerF,twoForm_creation_grade,←wedgeFock_grade]
  exact wedgeFock_even_comm_all (gradeEmbed v) _ (gradeEmbed_even v (by decide))

noncomputable def stringSecondCap (n p:ℕ):ℝ:=(p:ℝ)*((n:ℝ)-p)/((n:ℝ)-1)

theorem stringSecondCap_nonneg (n p:ℕ) (hn:2≤n) (hp:p≤n):0≤stringSecondCap n p:=by
  unfold stringSecondCap
  have H:(p:ℝ)≤n:=by exact_mod_cast hp
  have Hn:(2:ℝ)≤n:=by exact_mod_cast hn
  positivity [sub_nonneg.mpr H,show 0≤(n:ℝ)-1 by linarith]

theorem stringSecond_breakpoint (n p:ℕ) (hn:2≤n) (hp:1≤p) (hpn:p<n)
    (a b e:ℝ) (he:0≤e)
    (h₁:b≤((n:ℝ)-p+1)*a)
    (h₂:b≤stringSecondCap n (p-1)*e):
    e-2*a+b≤stringSecondCap n p*e:=by
  let m:ℝ:=(p:ℝ)-1
  let N:ℝ:=(n:ℝ)-1
  have hm:0≤m:=by
    unfold m
    have H:(1:ℝ)≤p:=by exact_mod_cast hp
    linarith
  have hN:0<N:=by
    unfold N
    have H:(2:ℝ)≤n:=by exact_mod_cast hn
    linarith
  have hD:0≤(n:ℝ)-p-1:=by
    have H:((p+1:ℕ):ℝ)≤n:=by exact_mod_cast (show p+1≤n by omega)
    push_cast at H
    linarith
  have hb:b≤((n:ℝ)-p+1)*(m/N*e):=by
    unfold stringSecondCap at h₂
    rw [Nat.cast_sub hp] at h₂
    unfold m N
    convert h₂ using 1
    ring
  have hbreak: e-2*(m/N*e)+((n:ℝ)-p+1)*(m/N*e)=stringSecondCap n p*e:=by
    unfold m N stringSecondCap
    have hNZ:(n:ℝ)-1≠0:=hN.ne'
    field_simp [hNZ]
    ring
  by_cases H:a≤m/N*e
  · have H' := mul_le_mul_of_nonneg_left H hD
    linarith only [h₁,H',hbreak]
  · have H':m/N*e≤a:=le_of_not_ge H
    linarith only [hb,H',hbreak]

theorem stringSecond_actual (n:ℕ) (hn:2≤n) (v:Form (2*n) 2) (hv:IsUnit v):
    ∀ p:ℕ,p<n→∀ u:Form (2*n) (2*p),
      Inner.inner ℂ (subsetPowerF v p) (gradeEmbed u)=0 →
      ‖star (twoFormLower v) (gradeEmbed u)‖^2≤stringSecondCap n p*‖gradeEmbed u‖^2:=by
  intro p
  induction p with
  | zero =>
    intro hp u ho
    rw [subsetPowerF_zero,fockDelta_inner_left] at ho
    have he:gradeEmbed u=0:=by
      ext S
      by_cases hS:S.card=0
      · have hS':S=∅:=Finset.card_eq_zero.mp hS
        rw [hS',ho]
        rfl
      · rw [gradeEmbed_support _ _ (by simpa using hS)]
        rfl
    rw [he,map_zero]
    simp
  | succ p ih =>
    intro hp u ho
    let A:=twoFormLower v
    let x:=gradeEmbed u
    let z:=A x
    let y:=star A x
    let u':Form (2*n) (2*p+2):=regrade (by omega) u
    let g:=contractGrade v u'
    have hz:gradeEmbed g=z:=by
      unfold g z x A u'
      rw [contractGrade_embed,gradeEmbed_regrade]
    have hperp:Inner.inner ℂ (subsetPowerF v p) (gradeEmbed g)=0:=by
      rw [hz]
      change Inner.inner ℂ (subsetPowerF v p) (A x)=0
      rw [←LinearMap.adjoint_inner_left,←LinearMap.star_eq_adjoint]
      unfold A
      rw [string_creation_power]
      exact ho
    have H:=ih (by omega) g hperp
    rw [hz] at H
    change ‖star A z‖^2≤stringSecondCap n p*‖z‖^2 at H
    have Hinner:Inner.inner ℂ z z=Inner.inner ℂ (star A z) x:=by
      unfold z
      rw [LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_left]
    have hCS:‖z‖^2≤‖star A z‖*‖x‖:=by
      have he:=congrArg norm Hinner
      rw [inner_self_eq_norm_sq_to_K] at he
      rw [norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at he
      rw [he]
      exact norm_inner_le_norm (𝕜:=ℂ) (star A z) x
    have hZ:‖z‖^2≤stringSecondCap n p*‖x‖^2:=by
      by_cases hz0:‖z‖=0
      · rw [hz0]; simp
        exact mul_nonneg (stringSecondCap_nonneg n p hn (by omega)) (sq_nonneg _)
      have hsq:=pow_le_pow_left₀ (sq_nonneg _) hCS 2
      rw [mul_pow] at hsq
      have hh:=mul_le_mul_of_nonneg_right H (sq_nonneg ‖x‖)
      apply le_of_mul_le_mul_right _ (show 0<‖z‖^2 by positivity)
      nlinarith only [hsq,hh]
    have HA:=pairAffine_homogeneous (n:=n) (m:=p+1) (by omega) (by omega) (by omega) v hv u
    dsimp only at HA
    let a:=twoFormOccupation v x/2
    have h1:‖z‖^2≤((n:ℝ)-(p+1:ℕ)+1)*a:=by
      unfold a z x A
      convert HA.1 using 1
      ring
    have h2:‖z‖^2≤stringSecondCap n (p+1-1)*‖x‖^2:=by simpa using hZ
    have Hb:=stringSecond_breakpoint n (p+1) hn (by omega) hp a (‖z‖^2) (‖x‖^2) (sq_nonneg _) h1 h2
    have He:‖y‖^2=‖x‖^2-2*a+‖z‖^2:=by
      unfold a twoFormOccupation y z A
      ring
    rw [←He] at Hb
    exact Hb

end YangEvenCuts
