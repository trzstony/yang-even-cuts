import YangEvenCuts.TransportOneStepAbstract
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem transport_commute_apply (A B:EndOp E) (h:A*B=B*A) (x:E):A (B x)=B (A x):=
  congrArg (fun T:EndOp E=>T x) h

theorem transport_commute_sq_apply (A B:EndOp E) (h:A*B=B*A) (x:E):A ((B^2) x)=(B^2) (A x):=by
  apply transport_commute_apply
  rw [pow_two,←mul_assoc,h,mul_assoc,h,←mul_assoc]

theorem transport_one_step_positive_projected (P V Q D:EndOp E) (b M:ℝ)
    (hb:0<b) (hM:0≤M) (hD:∀ x,b*‖x‖^2≤(Inner.inner ℂ x (D x)).re)
    (hcomm:Q*D=D*Q) (hQ:∀ x,‖Q x‖≤‖x‖)
    (hres:∀ x,‖(star P*P) (V (Q x))-V ((D^2) (Q x))‖≤M*‖Q x‖)
    (x:E) (hx:Q x=x):
    ‖P (V x)-transportPolar P (V (D x))‖≤M/b*‖x‖:=by
  have hres' (z:E):‖(star P*P) ((V*Q) z)-(V*Q) ((D^2) z)‖≤M*‖z‖:=by
    change ‖(star P*P) (V (Q z))-V (Q ((D^2) z))‖≤_
    rw [transport_commute_sq_apply Q D hcomm]
    exact (hres z).trans (mul_le_mul_of_nonneg_left (hQ z) hM)
  have hh:=transport_one_step_positive P (V*Q) D b M hb hM hD hres' x
  have hDx:Q (D x)=D x:=by rw [transport_commute_apply Q D hcomm,hx]
  change ‖P (V (Q x))-transportPolar P (V (Q (D x)))‖≤_ at hh
  rwa [hx,hDx] at hh

theorem transport_one_step_negative_projected (P V Q D:EndOp E) (b M:ℝ)
    (hb:0<b) (hM:0≤M) (hD:∀ x,b*‖x‖^2≤(Inner.inner ℂ x (D x)).re)
    (hcomm:Q*D=D*Q) (hQ:∀ x,‖Q x‖≤‖x‖)
    (hres:∀ x,‖(P*star P) (V (Q x))-V ((D^2) (Q x))‖≤M*‖Q x‖)
    (x:E) (hx:Q x=x):
    ‖P (star (transportPolar P) (V x))-V (D x)‖≤M/b*‖x‖:=by
  have hres' (z:E):‖(P*star P) ((V*Q) z)-(V*Q) ((D^2) z)‖≤M*‖z‖:=by
    change ‖(P*star P) (V (Q z))-V (Q ((D^2) z))‖≤_
    rw [transport_commute_sq_apply Q D hcomm]
    exact (hres z).trans (mul_le_mul_of_nonneg_left (hQ z) hM)
  have hh:=transport_one_step_negative P (V*Q) D b M hb hM hD hres' x
  have hDx:Q (D x)=D x:=by rw [transport_commute_apply Q D hcomm,hx]
  change ‖P (star (transportPolar P) (V (Q x)))-V (Q (D x))‖≤_ at hh
  rwa [hx,hDx] at hh
end
end YangEvenCuts
