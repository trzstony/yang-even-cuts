import YangEvenCuts.InverseLocalGeneral
import YangEvenCuts.InverseProductCoord
namespace YangEvenCuts
open scoped BigOperators Matrix
set_option maxHeartbeats 500000

noncomputable def inverseProductBasis (a b c p:ℝ):Matrix (Fin 4) (Fin 4) ℂ:=
  inverseLocalAllBasis (inverseLocalS (inverseLocalAlpha a b c) p)
    (inverseLocalT (inverseLocalBeta a b c) p)
    (inverseLocalJ (inverseLocalAlpha a b c) (inverseLocalBeta a b c) p)

noncomputable def inverseProductValues (a b c p:ℝ):Fin 4→ℝ:=
  let A:=inverseLocalAlpha a b c
  let B:=inverseLocalBeta a b c
  let q:=inverseLocalQ a b c
  let s:=inverseLocalS A p
  let t:=inverseLocalT B p
  let j:=inverseLocalJ A B p
  ![inverseLocalHi s t j/q,inverseLocalLo s t j/q,Real.sqrt B*(1-p)/q,Real.sqrt B*(1-p)/q]

noncomputable def inverseProductLocalMap (a b c p:ℝ):Matrix (Fin 4) (Fin 4) ℂ:=
  let u:=fractionU a b c
  let w:=fractionU₂ b a c
  ((dilationG u:ℂ)⁻¹) • inverseLocalMatrix (weightedA u w) (weightedB u w) p

theorem inverseProductBasis_unitary (a b c p:ℝ):
    (inverseProductBasis a b c p).conjTranspose*inverseProductBasis a b c p=1:=
  inverseLocalAllBasis_unitary _ _ _

theorem inverseProductLocal_diag (a b c p:ℝ) (ha:0<a) (hab:a≤b) (hbc:b≤c) (hs:a+b+c=1) (hp:0≤p) (hp1:p≤1):
    let U:=inverseProductBasis a b c p
    let M:=inverseProductLocalMap a b c p
    U.conjTranspose*(M.conjTranspose*M)*U=Matrix.diagonal (fun i=>(inverseProductValues a b c p i:ℂ)):=by
  let u:=fractionU a b c
  let w:=fractionU₂ b a c
  let X:=weightedA u w
  let Y:=weightedB u w
  let A:=inverseLocalAlpha a b c
  let B:=inverseLocalBeta a b c
  let q:=inverseLocalQ a b c
  let g:=dilationG u
  let s:=inverseLocalS A p
  let t:=inverseLocalT B p
  let j:=inverseLocalJ A B p
  let o:=Real.sqrt B*(1-p)
  let U:=inverseProductBasis a b c p
  let M:=inverseLocalMatrix X Y p
  obtain ⟨hX,hY,hg⟩:=inverseLocal_scalar_weights a b c ha hab hbc hs
  change X^4=A at hX
  change Y^4=B at hY
  change g^2=q at hg
  have hg0:0<g:=dilationG_pos _
  have hX0:0≤X:=Real.sqrt_nonneg _
  have hY0:0≤Y:=Real.sqrt_nonneg _
  have hY2:Real.sqrt B=Y^2:=by rw [←hY,show Y^4=(Y^2)^2 by ring,Real.sqrt_sq (sq_nonneg Y)]
  have hj:j=X^2*Y^2*Real.sqrt (p*(1-p)):=by
    unfold j inverseLocalJ
    rw [←hX,←hY,show X^4*Y^4*p*(1-p)=(X^2*Y^2)^2*(p*(1-p)) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  have hgram:M.conjTranspose*M=!![(s:ℂ),(j:ℂ),0,0;(j:ℂ),(t:ℂ),0,0;0,0,(o:ℂ),0;0,0,0,(o:ℂ)]:=by
    rw [inverseLocalMatrix_gram X Y p hX0 hY0 hp hp1]
    change _=!![((1-p+A*p:ℝ):ℂ),(j:ℂ),0,0;(j:ℂ),((B*(1-p):ℝ):ℂ),0,0;0,0,((Real.sqrt B*(1-p):ℝ):ℂ),0;0,0,0,((Real.sqrt B*(1-p):ℝ):ℂ)]
    rw [←hX,←hY,hj,show Real.sqrt (Y^4)=Y^2 by rw [show Y^4=(Y^2)^2 by ring,Real.sqrt_sq (sq_nonneg Y)]]
  have hdiag:=inverseLocalAllBasis_diag s t j o (Real.sqrt_nonneg _)
  change U.conjTranspose*(!![(s:ℂ),(j:ℂ),0,0;(j:ℂ),(t:ℂ),0,0;0,0,(o:ℂ),0;0,0,0,(o:ℂ)]:Matrix (Fin 4) (Fin 4) ℂ)*U=_ at hdiag
  change U.conjTranspose*(((g:ℂ)⁻¹ • M).conjTranspose*((g:ℂ)⁻¹ • M))*U=_
  have hgstar:star ((g:ℂ)⁻¹)=(g:ℂ)⁻¹:=by rw [←Complex.ofReal_inv]; exact Complex.conj_ofReal _
  rw [Matrix.conjTranspose_smul,hgstar]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [←pow_two,inv_pow,show (g:ℂ)^2=(q:ℂ) by exact_mod_cast hg,hgram,hdiag]
  ext i k
  by_cases he:i=k
  · subst k
    rw [Matrix.smul_apply,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,smul_eq_mul]
    fin_cases i <;> simp [inverseProductValues,s,t,j,o,q,A,B,div_eq_mul_inv,mul_comm]
  · rw [Matrix.smul_apply,Matrix.diagonal_apply_ne _ he,Matrix.diagonal_apply_ne _ he,smul_zero]

theorem inverseProductValues_bounds (a b c p:ℝ) (ha:0<a) (hab:a≤b) (hbc:b≤c) (hs:a+b+c=1) (hp:0≤p) (hp1:p≤1):
    (∀ k,0 ≤ inverseProductValues a b c p k ∧ inverseProductValues a b c p k≤1) ∧
    (∀ k:Fin 4,k≠0→inverseProductValues a b c p k≤12/13) ∧
    (a/b)/4*(p-b)^2≤1-inverseProductValues a b c p 0:=by
  have H:=inverseLocal_spectrum a b c p ha hab hbc hs hp hp1
  dsimp only at H
  obtain ⟨h0,h1,h2,h3,h4,h5⟩:=H
  have ho:0≤Real.sqrt (inverseLocalBeta a b c)*(1-p)/inverseLocalQ a b c:=by
    apply div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hp1))
    exact (by norm_num:0≤(1:ℝ)).trans (inverseLocal_scalar_bounds a b c ha hab hbc hs).2.2.2.2.2.2.1
  refine ⟨?_,?_,?_⟩
  · intro k
    fin_cases k <;> simp only [inverseProductValues,Matrix.cons_val_zero,Matrix.cons_val_one] <;>
      first | exact ⟨h0.trans h1,h2⟩ | exact ⟨h0,h1.trans h2⟩ | exact ⟨ho,h4.trans (by norm_num)⟩
  · intro k hk
    fin_cases k <;> simp_all [inverseProductValues]
  · exact h5

end YangEvenCuts
