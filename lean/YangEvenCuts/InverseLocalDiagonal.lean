import YangEvenCuts.InverseLocalLine
import YangEvenCuts.InverseLocalTensor
namespace YangEvenCuts
open scoped BigOperators Matrix
set_option maxHeartbeats 500000

noncomputable def inverseLocalBasis (z:ℝ):Matrix (Fin 4) (Fin 4) ℂ:=
  let R:ℂ:=Real.sqrt (1+z^2)
  !![1/R,-(z:ℂ)/R,0,0;(z:ℂ)/R,1/R,0,0;0,0,1,0;0,0,0,1]

theorem inverseLocalBasis_unitary (z:ℝ):
    (inverseLocalBasis z).conjTranspose*inverseLocalBasis z=1:=by
  have hR:0<Real.sqrt (1+z^2):=Real.sqrt_pos.2 (by positivity)
  have h0:(Real.sqrt (1+z^2):ℂ)≠0:=by exact_mod_cast hR.ne'
  have h2:(Real.sqrt (1+z^2):ℂ)^2=1+(z:ℂ)^2:=by exact_mod_cast Real.sq_sqrt (show 0≤1+z^2 by positivity)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [inverseLocalBasis,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,Complex.conj_ofReal,Matrix.one_apply] <;>
    change _ = _ <;>
    try (field_simp [h0]; first | ring | exact h2.symm)
  all_goals exact h2.symm

theorem inverseLocalBasis_eigen (s t j o:ℝ) (hD:0<s-t) (hj:0≤j):
    let z:=inverseLocalZ s t j
    let L:=inverseLocalHi s t j
    let l:=inverseLocalLo s t j
    let G :Matrix (Fin 4) (Fin 4) ℂ:=!![s,j,0,0;j,t,0,0;0,0,o,0;0,0,0,o]
    G*inverseLocalBasis z=inverseLocalBasis z*Matrix.diagonal ![(L:ℂ),(l:ℂ),(o:ℂ),(o:ℂ)]:=by
  let z:=inverseLocalZ s t j
  let L:=inverseLocalHi s t j
  let l:=inverseLocalLo s t j
  obtain ⟨hz,h1,h2,h3,h4⟩:=inverseLocal_line s t j hD hj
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

theorem inverseLocalBasis_diag (s t j o:ℝ) (hD:0<s-t) (hj:0≤j):
    let z:=inverseLocalZ s t j
    let L:=inverseLocalHi s t j
    let l:=inverseLocalLo s t j
    let G :Matrix (Fin 4) (Fin 4) ℂ:=!![s,j,0,0;j,t,0,0;0,0,o,0;0,0,0,o]
    (inverseLocalBasis z).conjTranspose*G*inverseLocalBasis z=
      Matrix.diagonal ![(L:ℂ),(l:ℂ),(o:ℂ),(o:ℂ)]:=by
  dsimp only
  rw [Matrix.mul_assoc,inverseLocalBasis_eigen s t j o hD hj,←Matrix.mul_assoc,inverseLocalBasis_unitary,Matrix.one_mul]

end YangEvenCuts
