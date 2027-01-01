import YangEvenCuts.InversePairStationarity
import Mathlib.Data.Nat.Choose.Sum
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000

section
variable {R:Type*} [Ring R] [Algebra ℂ R]

theorem inverse_plane_poly (A B:R) (hc:Commute A B) (ha:A^3= -A) (hb:B^3= -B)
    (u v:ℂ) (htr:v^2=2*u-u^2):
    (1+u • A^2+v • A)*(1+u • B^2+v • B)=
      1+(v+u*v/3) • (A+B)+(u+u^2/6) • (A+B)^2+
        (u*v/3) • (A+B)^3+(u^2/6) • (A+B)^4:=by
  have ha4:A^4= -A^2:=by rw [show (4:ℕ)=3+1 by decide,pow_add,ha,pow_one,neg_mul,pow_two]
  have hb4:B^4= -B^2:=by rw [show (4:ℕ)=3+1 by decide,pow_add,hb,pow_one,neg_mul,pow_two]
  have h2:(A+B)^2=A^2+2 • (A*B)+B^2:=by
    rw [hc.add_pow]
    norm_num [Finset.sum_range_succ]
    noncomm_ring
  have h3:(A+B)^3= -A-B+3 • (A^2*B+A*B^2):=by
    rw [hc.add_pow]
    norm_num [Finset.sum_range_succ,ha,hb]
    noncomm_ring
  have h4:(A+B)^4= -A^2-B^2-8 • (A*B)+6 • (A^2*B^2):=by
    rw [hc.add_pow]
    norm_num [Finset.sum_range_succ,ha,hb,ha4,hb4, Nat.choose]
    noncomm_ring
  rw [h2,h3,h4]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_add,smul_sub,smul_neg,smul_smul,one_mul,mul_one]
  rw [←pow_two v,htr]
  module

theorem inverse_plane_poly_commute (A B T:R) (hc:Commute A B) (ha:A^3= -A) (hb:B^3= -B)
    (u v:ℂ) (htr:v^2=2*u-u^2) (hT:Commute (A+B) T):
    Commute ((1+u • A^2+v • A)*(1+u • B^2+v • B)) T:=by
  rw [inverse_plane_poly A B hc ha hb u v htr]
  exact (((((Commute.one_left T).add_left (hT.smul_left _)).add_left
    ((hT.pow_left 2).smul_left _)).add_left ((hT.pow_left 3).smul_left _)).add_left
      ((hT.pow_left 4).smul_left _))
end

section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem inverse_skew_square (C:EndOp E) (hC:C*C=0):
    (C-star C)^2= -(C*star C+star C*C):=by
  have hS:star C*star C=0:=by simpa only [star_mul,star_zero] using congrArg star hC
  rw [pow_two,sub_mul,mul_sub,mul_sub,hC,hS]
  abel

theorem inverse_skew_cube (C:EndOp E) (hC:C*C=0) (htr:C*star C*C=C):
    (C-star C)^3= -(C-star C):=by
  have hS:star C*star C=0:=by simpa only [star_mul,star_zero] using congrArg star hC
  have htS:star C*C*star C=star C:=by
    have H:=congrArg star htr
    simpa only [star_mul,star_star,mul_assoc] using H
  rw [pow_succ,inverse_skew_square C hC]
  calc
    _ = -(C*star C*C) + C*(star C*star C) - star C*(C*C)+star C*C*star C:=by noncomm_ring
    _ = _:=by rw [htr,hS,hC,htS]; simp; abel

theorem inverse_rotation_polynomial (C:EndOp E) (hC:C*C=0) (θ:ℝ):
    generalRotation C (Real.cos θ) (Real.sin θ)=
      1+(1-(Real.cos θ:ℂ)) • (C-star C)^2+(Real.sin θ:ℂ) • (C-star C):=by
  rw [generalRotation,inverse_skew_square C hC,smul_neg,←neg_smul]
  push_cast
  module

end
end YangEvenCuts
