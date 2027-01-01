import YangEvenCuts.TransportPhysical
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n:ℕ}
theorem transport_lower_gram_grade {k:ℕ} (w:Form (2*n) 2) (R:ℝ) (x:Form (2*n) k) :
    ∃ y:Form (2*n) k,(alN (star (transportP w R))+1) (gradeEmbed x)=gradeEmbed y := by
  by_cases hk:2≤k
  · obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le hk
    subst k
    let x':Form (2*n) (q+2):=regrade (Nat.add_comm 2 q) x
    have hx':gradeEmbed x'=gradeEmbed x:=gradeEmbed_regrade _ _
    obtain ⟨v,hv⟩:=transport_lower_grade w R x'
    rw [hx'] at hv
    obtain ⟨y,hy⟩:=transport_raise_grade w R v
    refine ⟨y+x,?_⟩
    rw [LinearMap.add_apply,one_apply_eq_self,alN,mul_apply_eq_comp,star_star,hv,hy,gradeEmbed_add]
  · have hz:twoFormLower w (gradeEmbed x)=0:=by
      ext S
      rw [PiLp.zero_apply,twoFormLower_grade_support w x S (by omega)]
    refine ⟨x,?_⟩
    rw [LinearMap.add_apply,one_apply_eq_self,alN,mul_apply_eq_comp,star_star,transportP,star_star,normalizedLower,LinearMap.smul_apply,hz,smul_zero,map_zero,zero_add]

theorem transportPolar_lower_grade {k:ℕ} (w:Form (2*n) 2) (R:ℝ) (x:Form (2*n) (k+2)) :
    ∃ y:Form (2*n) k, star (transportPolar (transportP w R)) (gradeEmbed x)=gradeEmbed y := by
  rw [transportPolar_adjoint]
  let P:=star (transportP w R)
  let z:=transportAbsInv P (gradeEmbed x)
  have hc:=spectralDiag_commutes_operator P (gradeProject (2*n) (k+2)) (fun q=>(Real.sqrt (q-1))⁻¹)
    (transport_grade_comm P (transport_lower_gram_grade w R))
  have hz:gradeProject (2*n) (k+2) z=z:=by
    have h:=congrArg (fun M:FockOp n=>M (gradeEmbed x)) hc
    change gradeProject (2*n) (k+2) z=transportAbsInv P (gradeProject (2*n) (k+2) (gradeEmbed x)) at h
    rw [gradeProject_fix] at h
    exact h
  let v:Form (2*n) (k+2):=fun S=>z S.val
  have hv:gradeEmbed v=z:=hz
  obtain ⟨y,hy⟩:=transport_lower_grade w R v
  refine ⟨y,?_⟩
  change P z=gradeEmbed y
  rw [←hv]
  exact hy

theorem transportPolar_raise_power {k:ℕ} (w:Form (2*n) 2) (R:ℝ) (l:ℕ) (x:Form (2*n) k) :
    ∃ y:Form (2*n) (k+2*l), (transportPolar (transportP w R)^l) (gradeEmbed x)=gradeEmbed y := by
  induction l with
  | zero =>
    refine ⟨regrade (by omega) x,?_⟩
    rw [pow_zero,one_apply_eq_self,gradeEmbed_regrade]
  | succ l ih =>
    obtain ⟨v,hv⟩:=ih
    obtain ⟨y,hy⟩:=transportPolar_raise_grade w R v
    refine ⟨regrade (by omega) y,?_⟩
    rw [pow_succ',mul_apply_eq_comp,hv,hy,gradeEmbed_regrade]

theorem transportPolar_lower_power {k:ℕ} (w:Form (2*n) 2) (R:ℝ) (l:ℕ) (x:Form (2*n) (k+2*l)) :
    ∃ y:Form (2*n) k, (star (transportPolar (transportP w R))^l) (gradeEmbed x)=gradeEmbed y := by
  induction l generalizing k with
  | zero =>
    refine ⟨regrade (by omega) x,?_⟩
    rw [pow_zero,one_apply_eq_self,gradeEmbed_regrade]
  | succ l ih =>
    let x':Form (2*n) ((k+2*l)+2):=regrade (by omega) x
    obtain ⟨v,hv⟩:=transportPolar_lower_grade w R x'
    obtain ⟨y,hy⟩:=ih v
    refine ⟨y,?_⟩
    have hx':gradeEmbed x'=gradeEmbed x:=gradeEmbed_regrade _ _
    rw [pow_succ,mul_apply_eq_comp,←hx']
    change (star (transportPolar (transportP w R))^l) (star (transportPolar (transportP w R)) (gradeEmbed x'))=_
    rw [hv,hy]
end
end YangEvenCuts
