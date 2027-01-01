import YangEvenCuts.InverseOddPlane
namespace YangEvenCuts

/-- The empty, two singly occupied, and doubly occupied coefficient maps of
the bivector exponential after factoring out exp Z₀.  Multiplication is the
exterior multiplication of the remaining modes.  The two singly occupied
coefficients are odd; their product has square zero and kills either one. -/
theorem inversePlane_chart_coefficients {A:Type*} [Ring A] [Algebra ℂ A]
    (u v:A) (C S c:ℂ) (hunit:C^2+S^2=1)
    (hu:u*u=0) (hv:v*v=0) (huv:v*u= -(u*v))
    (hh:C-S*c≠0):
    let h:=C-S*c
    let W:=1+(S/h) • (u*v)
    (h • W=C • (1:A)-S • (c • (1:A)-u*v)) ∧
    (h • (W*((1/h) • u))=u) ∧
    (h • (W*((1/h) • v))=v) ∧
    (h • (W*(((S+C*c)/h) • (1:A)-(1/h^2) • (u*v)))=
      S • (1:A)+C • (c • (1:A)-u*v)):=by
  dsimp only
  let h:=C-S*c
  let w:=u*v
  have hwu:w*u=0:=by
    unfold w
    rw [mul_assoc,huv,mul_neg,←mul_assoc,hu,zero_mul,neg_zero]
  have hwv:w*v=0:=by unfold w; rw [mul_assoc,hv,mul_zero]
  have hww:w*w=0:=by unfold w; rw [←mul_assoc,show u*v*u=0 from hwu,zero_mul]
  have hh':h≠0:=hh
  change (h • (1+(S/h) • w)=C • (1:A)-S • (c • (1:A)-w)) ∧
    (h • ((1+(S/h) • w)*((1/h) • u))=u) ∧
    (h • ((1+(S/h) • w)*((1/h) • v))=v) ∧
    (h • ((1+(S/h) • w)*(((S+C*c)/h) • (1:A)-(1/h^2) • w))=
      S • (1:A)+C • (c • (1:A)-w))
  have hsh:h*(S/h)=S:=by field_simp
  have hih:h*(1/h)=1:=by field_simp
  have hsc:h*((S+C*c)/h)=S+C*c:=by field_simp
  have hlast:h*((S/h)*((S+C*c)/h)-1/h^2)=-C:=by
    field_simp
    unfold h
    linear_combination hunit
  refine ⟨?_,?_,?_,?_⟩
  · rw [smul_add,smul_smul,hsh,smul_sub,smul_smul]
    unfold h
    module
  · rw [add_mul,one_mul,smul_mul_assoc,mul_smul_comm,hwu,smul_zero,smul_zero,add_zero,smul_smul,hih,one_smul]
  · rw [add_mul,one_mul,smul_mul_assoc,mul_smul_comm,hwv,smul_zero,smul_zero,add_zero,smul_smul,hih,one_smul]
  · simp only [add_mul,mul_sub,one_mul,smul_mul_assoc,mul_smul_comm,mul_one,hww,smul_zero,smul_add,smul_sub,smul_smul]
    rw [hsc]
    have he:h*(S/h*((S+C*c)/h))-h*(1/h^2)=-C:=by rw [←mul_sub]; exact hlast
    calc
      _=(S+C*c) • (1:A)+(h*(S/h*((S+C*c)/h))-h*(1/h^2)) • w:=by module
      _=_:=by rw [he]; module

noncomputable def inverseChartCreator {d:ℕ} (u:Fin d→ℂ):MajoranaOp d:=
  ∑ i,u i • Reused.cre i

theorem inverseChartCreator_anti {d:ℕ} (u v:Fin d→ℂ):
    inverseChartCreator v*inverseChartCreator u= -(inverseChartCreator u*inverseChartCreator v):=by
  unfold inverseChartCreator
  rw [Finset.sum_mul,Finset.sum_mul,←Finset.sum_neg_distrib]
  simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul,←Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [inverse_cre_anti j i,mul_comm (v i) (u j),smul_neg,neg_neg]

theorem inverseChartCreator_sq {d:ℕ} (u:Fin d→ℂ):inverseChartCreator u*inverseChartCreator u=0:=by
  have H:=inverseChartCreator_anti u u
  have H2:(2:ℂ) • (inverseChartCreator u*inverseChartCreator u)=0:=by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp H
  exact (smul_eq_zero.mp H2).resolve_left (by norm_num)

theorem inversePlane_chart_actual {d:ℕ} (u v:Fin d→ℂ) (C S c:ℂ)
    (hunit:C^2+S^2=1) (hh:C-S*c≠0):
    let U:=inverseChartCreator u
    let V:=inverseChartCreator v
    let h:=C-S*c
    let W:=1+(S/h) • (U*V)
    (h • W=C • (1:MajoranaOp d)-S • (c • (1:MajoranaOp d)-U*V)) ∧
    (h • (W*((1/h) • U))=U) ∧
    (h • (W*((1/h) • V))=V) ∧
    (h • (W*(((S+C*c)/h) • (1:MajoranaOp d)-(1/h^2) • (U*V)))=
      S • (1:MajoranaOp d)+C • (c • (1:MajoranaOp d)-U*V)) :=
  inversePlane_chart_coefficients _ _ C S c hunit (inverseChartCreator_sq u) (inverseChartCreator_sq v) (inverseChartCreator_anti u v) hh

end YangEvenCuts
