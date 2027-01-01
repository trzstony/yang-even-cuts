import YangEvenCuts.TransportPolarCross
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem transport_power_contract (U:EndOp E) (hU:∀ x,‖U x‖≤‖x‖) (l:ℕ) (x:E) :
    ‖(U^l) x‖≤‖x‖ := by
  induction l with
  | zero => simp
  | succ l ih => rw [pow_succ',mul_apply_eq_comp]; exact (hU _).trans ih

theorem transport_power_comm_bound (B U:EndOp E) (M:ℝ) (hM:0≤M)
    (hU:∀ x,‖U x‖≤‖x‖)
    (hC:∀ x,‖(B*U-U*B) x‖≤M*‖x‖) (l:ℕ) (x:E) :
    ‖(B*U^l-U^l*B) x‖≤(l:ℝ)*M*‖x‖ := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ',show B*(U*U^l)-(U*U^l)*B=
      U*(B*U^l-U^l*B)+(B*U-U*B)*U^l by noncomm_ring,
      LinearMap.add_apply,mul_apply_eq_comp,mul_apply_eq_comp]
    calc
      _ ≤ ‖U ((B*U^l-U^l*B) x)‖+‖(B*U-U*B) ((U^l) x)‖:=norm_add_le _ _
      _ ≤ (l:ℝ)*M*‖x‖+M*‖x‖:=add_le_add ((hU _).trans ih)
        ((hC _).trans (mul_le_mul_of_nonneg_left (transport_power_contract U hU l x) hM))
      _ = _:=by push_cast; ring

theorem transport_polar_comm (A:EndOp E) :
    (A*star A)*transportPolar A-transportPolar A*(A*star A)=
      transportPolar A*(star A*A-A*star A) := by
  rw [transportPolar_intertwine]
  noncomm_ring

theorem transport_polar_star_comm (A:EndOp E) :
    (A*star A)*star (transportPolar A)-star (transportPolar A)*(A*star A)=
      -(star A*A-A*star A)*star (transportPolar A) := by
  have h:=congrArg Star.star (transport_polar_comm A)
  simp only [star_sub,star_mul,star_star] at h
  calc
    _=-(star (transportPolar A)*(A*star A)-(A*star A)*star (transportPolar A)):=by noncomm_ring
    _= _:=by rw [h]; noncomm_ring

noncomputable def transportShift (A:EndOp E) (l:ℤ):EndOp E :=
  if 0≤l then transportPolar A^l.toNat else (star (transportPolar A))^(-l).toNat

theorem transportShift_contract (A:EndOp E) (l:ℤ) (x:E) :
    ‖transportShift A l x‖≤‖x‖ := by
  unfold transportShift
  split_ifs
  · exact transport_power_contract _ (transportPolar_contract A) _ x
  · exact transport_power_contract _ (transportPolar_star_contract A) _ x

theorem transportShift_rough (A:EndOp E) (M:ℝ) (hM:0≤M)
    (hC:∀ x,‖(star A*A-A*star A) x‖≤M*‖x‖) (l:ℤ) (x:E) :
    ‖(A*star A*transportShift A l-transportShift A l*(A*star A)) x‖≤(l.natAbs:ℝ)*M*‖x‖ := by
  unfold transportShift
  split_ifs with hl
  · have h:=transport_power_comm_bound (A*star A) (transportPolar A) M hM (transportPolar_contract A)
      (fun y=>by rw [transport_polar_comm,mul_apply_eq_comp]; exact (transportPolar_contract A _).trans (hC y))
      l.toNat x
    have he:l.toNat=l.natAbs:=by omega
    rw [he] at h ⊢
    exact h
  · have h:=transport_power_comm_bound (A*star A) (star (transportPolar A)) M hM (transportPolar_star_contract A)
      (fun y=>by
        rw [transport_polar_star_comm,neg_mul,LinearMap.neg_apply,norm_neg,mul_apply_eq_comp]
        exact (hC _).trans (mul_le_mul_of_nonneg_left (transportPolar_star_contract A y) hM))
      (-l).toNat x
    have hneg:0≤-l:=by omega
    have he:(-l).toNat=l.natAbs:=by omega
    rw [he] at h ⊢; exact h
end
end YangEvenCuts
