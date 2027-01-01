import YangEvenCuts.FrameOneBodyEigen
import YangEvenCuts.WickDerivativeMatrix

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}
variable {H:Matrix (Fin d) (Fin d) ℂ}

theorem hermitian_trace_real (hH:H.IsHermitian) :
    (Matrix.trace H).re=∑ i, hH.eigenvalues i := by
  rw [hH.trace_eq_sum_eigenvalues,Complex.re_sum]
  simp

theorem hermitian_HS_trace (hH:H.IsHermitian) :
    wickHSsq H=(Matrix.trace (H*H)).re := by
  classical
  unfold wickHSsq Matrix.trace
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j,‖H i j‖^2)=Complex.re (∑ j,H i j*H j i)
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he:=congrFun (congrFun hH j) i
  change star (H i j)=H j i at he
  rw [←he,mul_comm,Complex.star_def]
  rw [Complex.conj_mul']
  rw [←Complex.ofReal_pow,Complex.ofReal_re]

theorem hermitian_HS_eigenvalues (hH:H.IsHermitian) :
    wickHSsq H=∑ i,(hH.eigenvalues i)^2 := by
  rw [hermitian_HS_trace hH]
  let U:=hH.eigenvectorUnitary
  let D:Matrix (Fin d) (Fin d) ℂ:=Matrix.diagonal (fun i=>(hH.eigenvalues i:ℂ))
  have hdiag : H=(U:Matrix (Fin d) (Fin d) ℂ)*D*star (U:Matrix (Fin d) (Fin d) ℂ) := by
    have h:=hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hU:star (U:Matrix (Fin d) (Fin d) ℂ)*(U:Matrix (Fin d) (Fin d) ℂ)=1:=Unitary.coe_star_mul_self U
  have hm:H*H=(U:Matrix (Fin d) (Fin d) ℂ)*(D*D)*star (U:Matrix (Fin d) (Fin d) ℂ):=by
    rw [hdiag]
    calc
      _ = (U:Matrix (Fin d) (Fin d) ℂ)*D*(star (U:Matrix (Fin d) (Fin d) ℂ)*(U:Matrix (Fin d) (Fin d) ℂ))*D*star (U:Matrix (Fin d) (Fin d) ℂ) := by noncomm_ring
      _ = _ := by rw [hU,mul_one,Matrix.mul_assoc (U:Matrix (Fin d) (Fin d) ℂ) D D]
  rw [hm,Matrix.trace_mul_cycle, hU,one_mul,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.re_sum]
  simp [D,pow_two]

end
end YangEvenCuts
