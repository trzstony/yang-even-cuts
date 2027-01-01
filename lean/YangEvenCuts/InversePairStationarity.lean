import YangEvenCuts.InverseToggle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {d:ℕ}
local notation "F" => Reused.Fk (Fin d)
local notation "AOp" => EndOp F

noncomputable def inversePairCreator (i j:Fin d):AOp:=Reused.cre i*Reused.cre j

theorem inversePairCreator_sq (i j:Fin d):inversePairCreator i j*inversePairCreator i j=0:=by
  have hh:=car_pair_sq Reused.ann Reused.car_ann i j
  have h:=congrArg star hh
  simpa only [star_mul,star_zero,Reused.star_ann,inversePairCreator] using h

theorem inversePairCreator_triple (i j:Fin d) (hij:i≠j):
    inversePairCreator i j*star (inversePairCreator i j)*inversePairCreator i j=inversePairCreator i j:=by
  have h:=congrArg star (car_pair_triple Reused.ann Reused.car_ann i j hij)
  simp only [star_mul,star_star,Reused.star_ann] at h
  unfold inversePairCreator
  simpa only [star_mul,←Reused.star_ann,star_star,mul_assoc] using h

noncomputable def inversePairRotation (i j:Fin d) (ζ:ℂ) (θ:ℝ):AOp:=
  generalRotation (ζ • inversePairCreator i j) (Real.cos θ) (Real.sin θ)

theorem inversePairRotation_unitary (i j:Fin d) (hij:i≠j) (ζ:ℂ) (hζ:‖ζ‖=1) (θ:ℝ):
    star (inversePairRotation i j ζ θ)*inversePairRotation i j ζ θ=1:=by
  unfold inversePairRotation
  apply generalRotation_star_mul
  · rw [smul_mul_assoc,mul_smul_comm,smul_smul,inversePairCreator_sq,smul_zero]
  · have hz:ζ*star ζ=1:=by rw [Complex.star_def,Complex.mul_conj',hζ]; norm_num
    simp only [star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,inversePairCreator_triple i j hij]
    have hscalar:ζ*ζ*star ζ=ζ:=by rw [mul_assoc,hz,mul_one]
    congr 1
    calc
      _=ζ*ζ*star ζ:=by ring
      _=ζ:=hscalar
  · nlinarith [Real.sin_sq_add_cos_sq θ]

theorem inverseDamp_pairCreate (z:ℝ) (i j:Fin d) (f:F):
    inverseDamp z (inversePairCreator i j f)=(Real.exp (-z):ℂ) • inversePairCreator i j (inverseDamp z f):=by
  unfold inverseDamp inversePairCreator
  have he:(fockD (fun (_:Fin d)=>Real.exp (-z/2)))*(Reused.cre i*Reused.cre j)=
      (Real.exp (-z):ℂ) • ((Reused.cre i*Reused.cre j)*fockD (fun (_:Fin d)=>Real.exp (-z/2))):=by
    rw [←mul_assoc,fockD_cre,smul_mul_assoc,mul_assoc,fockD_cre,mul_smul_comm,smul_smul,←Complex.ofReal_mul,
      ←Real.exp_add,show -z/2+ -z/2= -z by ring,mul_assoc]
  exact congrArg (fun A:AOp=>A f) he

theorem inverseDamp_pairAnn (z:ℝ) (i j:Fin d) (f:F):
    inverseDamp z (star (inversePairCreator i j) f)=(Real.exp z:ℂ) • star (inversePairCreator i j) (inverseDamp z f):=by
  unfold inverseDamp inversePairCreator
  have hsingle (k:Fin d):(fockD (fun (_:Fin d)=>Real.exp (-z/2)))*Reused.ann k=
      (Real.exp (z/2):ℂ) • (Reused.ann k*fockD (fun (_:Fin d)=>Real.exp (-z/2))):=by
    rw [fockD_ann,smul_smul,←Complex.ofReal_mul,←Real.exp_add,show z/2+ -z/2=0 by ring,Real.exp_zero,Complex.ofReal_one,one_smul]
  have he:(fockD (fun (_:Fin d)=>Real.exp (-z/2)))*(Reused.ann j*Reused.ann i)=
      (Real.exp z:ℂ) • ((Reused.ann j*Reused.ann i)*fockD (fun (_:Fin d)=>Real.exp (-z/2))):=by
    rw [←mul_assoc,hsingle,smul_mul_assoc,mul_assoc,hsingle,mul_smul_comm,smul_smul,←Complex.ofReal_mul,
      ←Real.exp_add,show z/2+z/2=z by ring,mul_assoc]
  rw [star_mul,←Reused.star_ann,←Reused.star_ann,star_star,star_star]
  exact congrArg (fun A:AOp=>A f) he
end YangEvenCuts
