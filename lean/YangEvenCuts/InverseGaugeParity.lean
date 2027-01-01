import YangEvenCuts.PhysicalRotationReturn
import YangEvenCuts.ComplexRotationReturn
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 450000

theorem inverse_neg_pow_even (m:ℕ) (h:Even m):(-1:ℂ)^m=1:=by obtain ⟨k,hk⟩:=h; rw [hk,←two_mul,pow_mul]; norm_num

theorem inverse_rotationGauge_add (a b:ℕ):
    rotationGaugePhase (a+b)=rotationGaugePhase a*rotationGaugePhase b*(-1:ℂ)^(a*b):=by
  induction b with
  | zero => simp [rotationGaugePhase]
  | succ b ih =>
    rw [Nat.add_succ,rotationGaugePhase,ih,rotationGaugePhase, Nat.mul_succ, pow_add]
    simp only [pow_add]
    ring

theorem inverse_rotationGauge_even (a:ℕ):rotationGaugePhase (2*a)=(-1:ℂ)^a:=by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [show 2*(a+1)=2*a+2 by omega,inverse_rotationGauge_add,ih]
    have h:(-1:ℂ)^(2*a*2)=1:=inverse_neg_pow_even _ ⟨2*a,by omega⟩
    rw [h,mul_one,pow_succ]
    norm_num [rotationGaugePhase]

theorem inverse_rotationGauge_common (a i j:ℕ) (h:Even (i+j)):
    rotationGaugePhase (a+i)*rotationGaugePhase (a+j)=rotationGaugePhase i*rotationGaugePhase j:=by
  rw [inverse_rotationGauge_add,inverse_rotationGauge_add]
  calc
    _=(rotationGaugePhase a*rotationGaugePhase a)*(rotationGaugePhase i*rotationGaugePhase j)*
      (-1:ℂ)^(a*(i+j)):=by rw [Nat.mul_add,pow_add]; ring
    _=_:=by rw [rotationGaugePhase_sq,inverse_neg_pow_even _ (h.mul_left a),one_mul,mul_one]

theorem inverse_rotationGauge_switch (i j:ℕ) (h:Even (i+j)):
    rotationGaugePhase i*rotationGaugePhase j*(-1:ℂ)^i=rotationGaugePhase (i+j):=by
  rw [inverse_rotationGauge_add]
  have hp:(-1:ℂ)^(i*j)=(-1:ℂ)^i:=by
    by_cases hi:Even i
    · rw [inverse_neg_pow_even _ (hi.mul_right j),inverse_neg_pow_even _ hi]
    · have hj:Odd j:=by
        rw [Nat.even_iff] at h hi
        rw [Nat.odd_iff]
        omega
      obtain ⟨v,hv⟩:=hj
      rw [hv,Nat.mul_add,show i*(2*v)=(2*(i*v)) by ring,pow_add,inverse_neg_pow_even _ ⟨i*v,by omega⟩,one_mul,mul_one]
  rw [hp]

end YangEvenCuts
