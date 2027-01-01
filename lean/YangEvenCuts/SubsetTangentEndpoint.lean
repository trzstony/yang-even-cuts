import YangEvenCuts.SubsetTangentStationary
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 800000
variable {n:ℕ}

theorem subsetTangent_Q_scale (v:Form (2*n) 2) (r:ℕ) (h:0<‖subsetPowerF v r‖):
    subsetPowerF v r=(‖subsetPowerF v r‖:ℂ) • gradeEmbed (Q v r):=by
  rw [subsetPowerF_Q,smul_smul,mul_inv_cancel₀ (by exact_mod_cast h.ne'),one_smul]

theorem subsetTangent_orthogonal (r:ℕ) (hr:1≤r) (v:Form (2*n) 2) (x:PlaneFock n)
    (hn:0<‖subsetPowerF v r‖) (ha:0<‖Inner.inner ℂ (gradeEmbed (Q v r)) x‖)
    (hopt:∀ (g:Frame (2*n)) (w:Fin n→ℝ), (∀ i,0≤w i) → (∑ i,w i=1) →
      0<subsetElem Finset.univ w r → ‖Inner.inner ℂ (frameExteriorMap g (subsetQ w r)) x‖≤‖Inner.inner ℂ (gradeEmbed (Q v r)) x‖):
    ∀ u:Form (2*n) 2,Inner.inner ℂ (wedgeFock (subsetPowerF v (r-1)) (gradeEmbed u))
      (x-(Inner.inner ℂ (gradeEmbed (Q v r)) x) • gradeEmbed (Q v r))=0:=by
  intro u
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:r≠0)
  let p:=subsetPowerF v (j+1)
  let q:=gradeEmbed (Q v (j+1))
  let α:=Inner.inner ℂ q x
  let A:=‖α‖
  let c:=‖p‖
  let D:=wedgeFock (subsetPowerF v j) (gradeEmbed u)
  let R:=x-α • q
  have hp:p=(c:ℂ) • q:=subsetTangent_Q_scale v (j+1) hn
  have hc:0<c:=hn
  have hA:0<A:=ha
  have heq:‖Inner.inner ℂ x p‖=A*‖p‖:=by
    rw [show Inner.inner ℂ x p=(c:ℂ)*Inner.inner ℂ x q by rw [hp,inner_smul_right]]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,norm_inner_symm (𝕜:=ℂ) x q]
    change c*A=A*c
    ring
  have hraw:=subsetPower_global_raw (j+1) (by omega) x A hA.le hopt
  have hreal (w:Form (2*n) 2):
      (α*Inner.inner ℂ x (wedgeFock (subsetPowerF v j) (gradeEmbed w))).re=
        A^2*(Inner.inner ℂ q (wedgeFock (subsetPowerF v j) (gradeEmbed w))).re:=by
    let P:=fun θ:ℝ=>subsetPowerF (v+(θ:ℂ) • w) (j+1)
    let d:=wedgeFock (subsetPowerF v j) (gradeEmbed w)
    have hP0:P 0=p:=by unfold P p; simp
    have hder:HasDerivAt P ((j+1:ℝ) • d) 0:=subsetPowerF_derivative v w j
    have H:=subsetTangent_real x P ((j+1:ℝ) • d) A hder hA.le (fun θ=>hraw _) (by rw [hP0]; exact heq)
    rw [hP0] at H
    have hxp:star (Inner.inner ℂ x p)=(c:ℂ)*α:=by
      rw [show Inner.inner ℂ x p=(c:ℂ)*Inner.inner ℂ x q by rw [hp,inner_smul_right],star_mul]
      rw [mul_comm]
      change star (c:ℂ)*star (Inner.inner ℂ x q)=_
      rw [show star (c:ℂ)=(c:ℂ) from Complex.conj_ofReal c]
      congr 1
      exact inner_conj_symm q x
    rw [hxp] at H
    have hpd:Inner.inner ℂ p ((j+1:ℝ) • d)=(c:ℂ)*((j+1:ℝ):ℂ)*Inner.inner ℂ q d:=by
      rw [show (j+1:ℝ) • d=((j+1:ℝ):ℂ) • d from rfl,inner_smul_right,
        show Inner.inner ℂ p d=(c:ℂ)*Inner.inner ℂ q d by rw [hp,inner_smul_left,starRingEnd_apply]; simp]
      ring
    rw [hpd,show (j+1:ℝ) • d=((j+1:ℝ):ℂ) • d from rfl,inner_smul_right] at H
    have H':c*(j+1:ℝ)*(α*Inner.inner ℂ x d).re=A^2*(c*(j+1:ℝ)*(Inner.inner ℂ q d).re):=by
      have h1:((c:ℂ)*α)*(((j+1:ℝ):ℂ)*Inner.inner ℂ x d)=((↑(c*(j+1:ℝ))):ℂ)*(α*Inner.inner ℂ x d):=by push_cast; ring
      have h2:(c:ℂ)*((j+1:ℝ):ℂ)*Inner.inner ℂ q d=((↑(c*(j+1:ℝ))):ℂ)*Inner.inner ℂ q d:=by push_cast; ring
      rw [h1,h2] at H
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at H ⊢
      exact H
    have hcj:0<c*(j+1:ℝ):=by positivity
    have H'' : c*(j+1:ℝ)*(α*Inner.inner ℂ x d).re=c*(j+1:ℝ)*(A^2*(Inner.inner ℂ q d).re):=by
      nlinarith only [H']
    exact (mul_right_inj' hcj.ne').mp H''
  have H₁:=hreal u
  have H₂:=hreal (Complex.I • u)
  rw [gradeEmbed_smul,wedgeFock_smul_right,inner_smul_right,inner_smul_right] at H₂
  change (α*Inner.inner ℂ x D).re=A^2*(Inner.inner ℂ q D).re at H₁
  change (α*(Complex.I*Inner.inner ℂ x D)).re=A^2*(Complex.I*Inner.inner ℂ q D).re at H₂
  have Hcomplex:α*Inner.inner ℂ x D=(A^2:ℝ) • Inner.inner ℂ q D:=by
    apply Complex.ext
    · simpa only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero] using H₁
    · rw [show α*(Complex.I*Inner.inner ℂ x D)=Complex.I*(α*Inner.inner ℂ x D) by ring] at H₂
      simp only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub] at H₂
      simp only [Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at H₂ ⊢
      linarith
  have hα:α≠0:=norm_pos_iff.mp ha
  have hinner:Inner.inner ℂ x D=star α*Inner.inner ℂ q D:=by
    apply mul_left_cancel₀ hα
    rw [Hcomplex,Complex.real_smul,←mul_assoc]
    rw [Complex.star_def,Complex.mul_conj']
    unfold A
    push_cast
    rfl
  have hR:Inner.inner ℂ R D=0:=by
    unfold R
    rw [inner_sub_left,inner_smul_left,starRingEnd_apply,hinner,sub_self]
  change Inner.inner ℂ D R=0
  rw [←inner_conj_symm D R,hR,map_zero]

end YangEvenCuts
