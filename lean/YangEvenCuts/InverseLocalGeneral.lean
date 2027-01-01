import YangEvenCuts.InverseLocalDiagonal
namespace YangEvenCuts
open scoped BigOperators Matrix
set_option maxHeartbeats 500000
theorem inverseLocal_line_general (s t j:ℝ) (hD:0<s-t+Real.sqrt ((s-t)^2+4*j^2)) (hj:0≤j):
    let z:=inverseLocalZ s t j
    let L:=inverseLocalHi s t j
    let l:=inverseLocalLo s t j
    0≤z ∧ s+j*z=L ∧ j+t*z=L*z ∧ -s*z+j= -l*z ∧ -j*z+t=l :=by
  let d:=s-t
  let R:=Real.sqrt (d^2+4*j^2)
  let z:=inverseLocalZ s t j
  let L:=inverseLocalHi s t j
  let l:=inverseLocalLo s t j
  have hR:0≤R:=Real.sqrt_nonneg _
  have hR2:R^2=d^2+4*j^2:=Real.sq_sqrt (by positivity)
  have H:0<d+R:=hD
  have hz:z=2*j/(d+R):=rfl
  have hL:L=(s+t+R)/2:=rfl
  have hl:l=(s+t-R)/2:=rfl
  have h1:s+j*z=L:=by
    rw [hz,hL]
    field_simp [H.ne']
    dsimp only [d] at hR2 ⊢
    nlinarith only [hR2]
  have h2:j+t*z=L*z:=by
    rw [hz,hL]
    field_simp [H.ne']
    dsimp only [d]
    ring
  refine ⟨by change 0≤z; rw [hz]; positivity,h1,h2,?_,?_⟩
  · change -s*z+j= -l*z
    rw [hl,hz]
    field_simp [H.ne']
    dsimp only [d]
    ring
  · change -j*z+t=l
    rw [hl]; nlinarith only [h1,hL]

theorem inverseLocalBasis_eigen_general (s t j o:ℝ) (hD:0<s-t+Real.sqrt ((s-t)^2+4*j^2)) (hj:0≤j):
    let z:=inverseLocalZ s t j
    let L:=inverseLocalHi s t j
    let l:=inverseLocalLo s t j
    let G :Matrix (Fin 4) (Fin 4) ℂ:=!![s,j,0,0;j,t,0,0;0,0,o,0;0,0,0,o]
    G*inverseLocalBasis z=inverseLocalBasis z*Matrix.diagonal ![(L:ℂ),(l:ℂ),(o:ℂ),(o:ℂ)]:=by
  let z:=inverseLocalZ s t j
  let L:=inverseLocalHi s t j
  let l:=inverseLocalLo s t j
  obtain ⟨hz,h1,h2,h3,h4⟩:=inverseLocal_line_general s t j hD hj
  have H1:(s:ℂ)+(j:ℂ)*(z:ℂ)=L:=by exact_mod_cast h1
  have H2:(j:ℂ)+(t:ℂ)*(z:ℂ)=(L:ℂ)*(z:ℂ):=by exact_mod_cast h2
  have H3:-(s:ℂ)*(z:ℂ)+(j:ℂ)= -(l:ℂ)*(z:ℂ):=by exact_mod_cast h3
  have H4:-(j:ℂ)*(z:ℂ)+(t:ℂ)=l:=by exact_mod_cast h4
  have hR:0<Real.sqrt (1+z^2):=Real.sqrt_pos.2 (by positivity)
  have h0:(Real.sqrt (1+z^2):ℂ)≠0:=by exact_mod_cast hR.ne'
  dsimp only [z,L,l] at H1 H2 H3 H4 h0
  dsimp only
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [inverseLocalBasis,Matrix.mul_apply,Matrix.diagonal_apply,Fin.sum_univ_succ] <;>
    try (field_simp [h0]; first | linear_combination H1 | linear_combination H2 | linear_combination H3 | linear_combination H4)

theorem inverseLocalBasis_diag_general (s t j o:ℝ) (hD:0<s-t+Real.sqrt ((s-t)^2+4*j^2)) (hj:0≤j):
    let z:=inverseLocalZ s t j
    let L:=inverseLocalHi s t j
    let l:=inverseLocalLo s t j
    let G :Matrix (Fin 4) (Fin 4) ℂ:=!![s,j,0,0;j,t,0,0;0,0,o,0;0,0,0,o]
    (inverseLocalBasis z).conjTranspose*G*inverseLocalBasis z=
      Matrix.diagonal ![(L:ℂ),(l:ℂ),(o:ℂ),(o:ℂ)]:=by
  dsimp only
  rw [Matrix.mul_assoc,inverseLocalBasis_eigen_general s t j o hD hj,←Matrix.mul_assoc,inverseLocalBasis_unitary,Matrix.one_mul]


noncomputable def inverseLocalAllBasis (s t j:ℝ):Matrix (Fin 4) (Fin 4) ℂ:=
  if 0<s-t+Real.sqrt ((s-t)^2+4*j^2) then inverseLocalBasis (inverseLocalZ s t j)
  else !![0,1,0,0;1,0,0,0;0,0,1,0;0,0,0,1]

theorem inverseLocalAllBasis_unitary (s t j:ℝ):
    (inverseLocalAllBasis s t j).conjTranspose*inverseLocalAllBasis s t j=1:=by
  unfold inverseLocalAllBasis
  split_ifs with h
  · exact inverseLocalBasis_unitary _
  · ext i k
    fin_cases i <;> fin_cases k <;>
      simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ]

theorem inverseLocalAllBasis_diag (s t j o:ℝ) (hj:0≤j):
    let L:=inverseLocalHi s t j
    let l:=inverseLocalLo s t j
    let G :Matrix (Fin 4) (Fin 4) ℂ:=!![s,j,0,0;j,t,0,0;0,0,o,0;0,0,0,o]
    (inverseLocalAllBasis s t j).conjTranspose*G*inverseLocalAllBasis s t j=
      Matrix.diagonal ![(L:ℂ),(l:ℂ),(o:ℂ),(o:ℂ)]:=by
  dsimp only
  unfold inverseLocalAllBasis
  split_ifs with h
  · exact inverseLocalBasis_diag_general s t j o h hj
  · have hR:0≤Real.sqrt ((s-t)^2+4*j^2):=Real.sqrt_nonneg _
    have he:=Real.sq_sqrt (show 0≤(s-t)^2+4*j^2 by positivity)
    have hst:s≤t:=by linarith
    have hsqrt:Real.sqrt ((s-t)^2+4*j^2)≤t-s:=by linarith
    have hzero:j=0:=by
      have hh:=pow_le_pow_left₀ hR hsqrt 2
      nlinarith only [hh,he,sq_nonneg j]
    have hL:inverseLocalHi s t j=t:=by
      rw [hzero,inverseLocalHi]
      simp only [zero_pow (by decide:2≠0),mul_zero,add_zero,Real.sqrt_sq_eq_abs,abs_of_nonpos (show s-t≤0 by linarith)]
      ring
    have hl:inverseLocalLo s t j=s:=by
      rw [hzero,inverseLocalLo]
      simp only [zero_pow (by decide:2≠0),mul_zero,add_zero,Real.sqrt_sq_eq_abs,abs_of_nonpos (show s-t≤0 by linarith)]
      ring
    rw [hL,hl,hzero]
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ]
end YangEvenCuts
