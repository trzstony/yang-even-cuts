import YangEvenCuts.InverseToggleSU2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
namespace YangEvenCuts

noncomputable def inversePlanePhaseDiagonal (p:ℂ):Matrix (Fin 2) (Fin 2) ℂ:=
  !![p,0;0,star p]

noncomputable def inversePlaneRealMatrix (θ:ℝ):Matrix (Fin 2) (Fin 2) ℂ:=
  !![(Real.cos θ:ℂ),-(Real.sin θ:ℂ);(Real.sin θ:ℂ),(Real.cos θ:ℂ)]

theorem inverse_toggle_phase_factor (z:ℂ) (b:ℝ) (hb:0≤b) (h:‖z‖^2+b^2=1):
    ∃ (p:ℂ) (θ:ℝ),‖p‖=1 ∧
      inverseToggleEvenMatrix z b=inversePlanePhaseDiagonal p*inversePlaneRealMatrix θ*inversePlanePhaseDiagonal p:=by
  let p:=Complex.exp ((((Complex.arg z)/2:ℝ):ℂ)*Complex.I)
  let θ:=Real.arcsin b
  have hp:‖p‖=1:=by
    unfold p
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hb1:b≤1:=by nlinarith [sq_nonneg ‖z‖]
  have hs:Real.sin θ=b:=Real.sin_arcsin (by linarith) hb1
  have hc:Real.cos θ=‖z‖:=by
    have hcos:0≤Real.cos θ:=Real.cos_nonneg_of_mem_Icc (Real.arcsin_mem_Icc _)
    have H:=Real.sin_sq_add_cos_sq θ
    rw [hs] at H
    exact le_antisymm (le_of_sq_le_sq (by linarith) (norm_nonneg _)) (le_of_sq_le_sq (by linarith) hcos)
  have hp2:p^2*(‖z‖:ℂ)=z:=by
    unfold p
    rw [←Complex.exp_nat_mul]; norm_num only [Nat.cast_ofNat]
    have he:(2:ℂ)*(((Complex.arg z)/2:ℝ):ℂ)*Complex.I=(Complex.arg z:ℂ)*Complex.I:=by push_cast; ring
    rw [←mul_assoc,he,mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I z
  have hpp:p*star p=1:=by rw [Complex.star_def,Complex.mul_conj',hp]; norm_num
  have hp2':(star p)^2*(‖z‖:ℂ)=star z:=by
    have hh:=congrArg star hp2
    simpa only [star_mul,star_pow,Complex.star_def,Complex.conj_ofReal,mul_comm] using hh
  refine ⟨p,θ,hp,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [inverseToggleEvenMatrix,inversePlanePhaseDiagonal,inversePlaneRealMatrix,Matrix.mul_apply,Fin.sum_univ_two,hc,hs]
  · change z=p*(‖z‖:ℂ)*p
    calc
      _=p^2*(‖z‖:ℂ):=hp2.symm
      _=_:=by ring
  · change (b:ℂ)=p*(b:ℂ)*star p
    rw [show p*(b:ℂ)*star p=(b:ℂ)*(p*star p) by ring,hpp,mul_one]
  · change (b:ℂ)=star p*(b:ℂ)*p
    rw [show star p*(b:ℂ)*p=(b:ℂ)*(p*star p) by ring,hpp,mul_one]
  · change star z=star p*(‖z‖:ℂ)*star p
    calc
      _=(star p)^2*(‖z‖:ℂ):=hp2'.symm
      _=_:=by ring

end YangEvenCuts
