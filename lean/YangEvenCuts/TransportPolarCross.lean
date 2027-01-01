import YangEvenCuts.TransportPolarBase
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem transport_spectral_intertwine (A:EndOp E) (B:EndOp F) (T:E→ₗ[ℂ] F) (f:ℝ→ℝ)
    (h:∀ x,T ((alN A+1) x)=(alN B+1) (T x)) :
    T.comp (spectralDiag A f)=(spectralDiag B f).comp T := by
  classical
  let a:=gramBasis A
  let b:=gramBasis B
  have ha (j:Fin (Module.finrank ℂ E)) :
      (alN A+1) (a j)=((gramEigenvalues A j+1:ℝ):ℂ) • a j := by
    apply a.repr.injective; ext i
    change (gramBasis A).repr ((alN A+1) (a j)) i=_
    rw [gramBasis_diag,map_smul,PiLp.smul_apply]
    simp only [a,OrthonormalBasis.repr_self,PiLp.single_apply,smul_eq_mul]
    split_ifs <;> simp_all
  have hf (j:Fin (Module.finrank ℂ E)) :
      spectralDiag A f (a j)=(f (gramEigenvalues A j+1):ℂ) • a j := by
    apply a.repr.injective; ext i
    change (gramBasis A).repr (spectralDiag A f (a j)) i=_
    rw [spectralDiag_repr,map_smul,PiLp.smul_apply]
    simp only [a,OrthonormalBasis.repr_self,PiLp.single_apply,smul_eq_mul]
    split_ifs <;> simp_all
  apply a.toBasis.ext
  intro j
  change T (spectralDiag A f (a j))=spectralDiag B f (T (a j))
  rw [hf,map_smul]
  apply b.repr.injective; ext i
  change (gramBasis B).repr ((f (gramEigenvalues A j+1):ℂ) • T (a j)) i=_
  rw [map_smul,PiLp.smul_apply,spectralDiag_repr,smul_eq_mul]
  have he:(alN B+1) (T (a j))=((gramEigenvalues A j+1:ℝ):ℂ) • T (a j):=by
    rw [←h,ha,map_smul]
  have hi:=congrArg (fun v:F=>(gramBasis B).repr v i) he
  rw [gramBasis_diag,map_smul,PiLp.smul_apply,smul_eq_mul] at hi
  by_cases hh:gramEigenvalues A j=gramEigenvalues B i
  · rw [hh]
  · have hne : ((gramEigenvalues B i+1:ℝ):ℂ) ≠ ((gramEigenvalues A j+1:ℝ):ℂ) := by
      intro hc
      apply hh
      have hreal:=Complex.ofReal_injective hc
      linarith
    have hz:(gramBasis B).repr (T (a j)) i=0:=by
      apply (mul_eq_zero.mp (show (((gramEigenvalues B i+1:ℝ):ℂ)-((gramEigenvalues A j+1:ℝ):ℂ))*
        (gramBasis B).repr (T (a j)) i=0 by rw [sub_mul,hi,sub_self])).resolve_left
      exact sub_ne_zero.mpr hne
    rw [hz,mul_zero,mul_zero]

theorem transport_cross_gram (A:EndOp E) (f:ℝ→ℝ) :
    A*spectralDiag A f=spectralDiag (star A) f*A := by
  apply transport_spectral_intertwine A (star A) A f
  intro x
  have he:A*(alN A+1)=(alN (star A)+1)*A:=by unfold alN; rw [star_star]; noncomm_ring
  exact congrArg (fun M:EndOp E=>M x) he

theorem transportPolar_adjoint (A:EndOp E) :
    star (transportPolar A)=transportPolar (star A) := by
  rw [transportPolar,transportPolar,star_mul,transportAbsInv,spectralDiag_star,transportAbsInv]
  have h:=transport_cross_gram (star A) (fun z=>(Real.sqrt (z-1))⁻¹)
  rw [star_star] at h
  exact h.symm

theorem transportPolar_star_contract (A:EndOp E) (x:E) :
    ‖star (transportPolar A) x‖≤‖x‖ := by
  rw [transportPolar_adjoint]
  exact transportPolar_contract _ _

theorem transportAbsInv_mul_gram (A:EndOp E) :
    transportAbsInv A*(star A*A)=transportAbs A := by
  rw [transportAbsInv,transport_gram_diag,spectralDiag_mul,transportAbs]
  apply spectralDiag_congr
  intro i
  simp only [add_sub_cancel_right]
  by_cases h:0<gramEigenvalues A i
  · have hs:Real.sqrt (gramEigenvalues A i)≠0:=(Real.sqrt_pos.2 h).ne'
    calc
      _ = (Real.sqrt (gramEigenvalues A i))⁻¹*(Real.sqrt (gramEigenvalues A i))^2:=by rw [Real.sq_sqrt h.le]
      _ = _:=by field_simp
  · have hz:gramEigenvalues A i=0:=le_antisymm (le_of_not_gt h) (gramEigenvalues_nonneg A i)
    simp [hz]

theorem transport_raise_polar_star (A:EndOp E) :
    A*star (transportPolar A)=transportAbs (star A) := by
  rw [transportPolar_adjoint,transportPolar]
  rw [←mul_assoc,show A*star A=star (star A)*star A by rw [star_star]]
  have h:=transportAbsInv_mul_gram (star A)
  have hc:Commute (star (star A)*star A) (transportAbsInv (star A)):=by
    rw [transport_gram_diag,transportAbsInv]
    unfold Commute SemiconjBy
    rw [spectralDiag_mul,spectralDiag_mul]
    apply spectralDiag_congr; intro i; ring
  rw [hc.eq,h]

theorem transportPolar_support (A:EndOp E) :
    transportPolar A*transportSupport A=transportPolar A := by
  unfold transportPolar
  rw [mul_assoc,transportAbsInv,transportSupport,spectralDiag_mul]
  congr 1
  apply spectralDiag_congr
  intro i
  simp only [add_sub_cancel_right]
  by_cases h:0<gramEigenvalues A i
  · simp [h]
  · have hz:gramEigenvalues A i=0:=le_antisymm (le_of_not_gt h) (gramEigenvalues_nonneg A i)
    simp [hz]

end
end YangEvenCuts
