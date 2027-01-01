import YangEvenCuts.TransportPolarPower
import YangEvenCuts.PairAffineCreation
import YangEvenCuts.TwoFormCommutator
import YangEvenCuts.NormalizedContraction
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n:ℕ}

noncomputable def transportP (w:Form (2*n) 2) (R:ℝ):FockOp n:=star (normalizedLower R w)
noncomputable def transportB (w:Form (2*n) 2) (R:ℝ):FockOp n:=transportP w R*star (transportP w R)
noncomputable def transportC (w:Form (2*n) 2):FockOp n:=twoFormLower w*star (twoFormLower w)-star (twoFormLower w)*twoFormLower w

theorem transportP_scale (w:Form (2*n) 2) (R:ℝ) :
    transportP w R=(((Real.sqrt R)⁻¹:ℝ):ℂ) • star (twoFormLower w) := by
  unfold transportP normalizedLower
  rw [star_smul]
  simp

theorem transport_comm_scale (w:Form (2*n) 2) (R:ℝ) (hR:0<R) :
    star (transportP w R)*transportP w R-transportB w R=((R⁻¹:ℝ):ℂ) • transportC w := by
  have h:(((Real.sqrt R)⁻¹:ℝ):ℂ)*(((Real.sqrt R)⁻¹:ℝ):ℂ)=((R⁻¹:ℝ):ℂ):=by
    rw [←Complex.ofReal_mul,←mul_inv_rev,Real.mul_self_sqrt hR.le]
  unfold transportB transportP transportC normalizedLower
  simp only [star_star,star_smul,Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,mul_smul_comm,smul_smul,h,smul_sub]

theorem transport_comm_bound (w:Form (2*n) 2) (hw:IsUnit w) (R:ℝ) (hR:0<R) (x:PlaneFock n) :
    ‖(star (transportP w R)*transportP w R-transportP w R*star (transportP w R)) x‖≤R⁻¹*‖x‖ := by
  change ‖(star (transportP w R)*transportP w R-transportB w R) x‖≤_
  rw [transport_comm_scale w R hR,LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le)]
  exact mul_le_mul_of_nonneg_left (twoFormLower_commutator_bound w hw x) (inv_nonneg.mpr hR.le)

theorem transport_rough_physical (w:Form (2*n) 2) (hw:IsUnit w) (R:ℝ) (hR:0<R)
    (l:ℤ) (x:PlaneFock n) :
    ‖(transportB w R*transportShift (transportP w R) l-transportShift (transportP w R) l*transportB w R) x‖≤
      (l.natAbs:ℝ)/R*‖x‖ := by
  unfold transportB
  rw [div_eq_mul_inv]
  exact transportShift_rough _ R⁻¹ (inv_nonneg.mpr hR.le) (transport_comm_bound w hw R hR) l x

theorem transport_raise_grade {k:ℕ} (w:Form (2*n) 2) (R:ℝ) (x:Form (2*n) k) :
    ∃ y:Form (2*n) (2+k), transportP w R (gradeEmbed x)=gradeEmbed y := by
  unfold transportP normalizedLower
  rw [star_smul]
  simp only [Complex.star_def,Complex.conj_ofReal,LinearMap.smul_apply,twoForm_creation_grade]
  exact ⟨(((Real.sqrt R)⁻¹:ℝ):ℂ) • wedge w x,(gradeEmbed_smul _ _).symm⟩

theorem transport_lower_grade {k:ℕ} (w:Form (2*n) 2) (R:ℝ) (x:Form (2*n) (k+2)) :
    ∃ y:Form (2*n) k, star (transportP w R) (gradeEmbed x)=gradeEmbed y := by
  rw [transportP,star_star,normalizedLower,LinearMap.smul_apply,←contractGrade_embed,←gradeEmbed_smul]
  exact ⟨_,rfl⟩

theorem transport_raise_gram_grade {k:ℕ} (w:Form (2*n) 2) (R:ℝ) (x:Form (2*n) k) :
    ∃ y:Form (2*n) k, (alN (transportP w R)+1) (gradeEmbed x)=gradeEmbed y := by
  obtain ⟨v,hv⟩:=transport_raise_grade w R x
  let v':Form (2*n) (k+2):=regrade (by omega) v
  have hv':gradeEmbed v'=gradeEmbed v:=gradeEmbed_regrade _ _
  obtain ⟨y,hy⟩:=transport_lower_grade w R v'
  refine ⟨y+x,?_⟩
  rw [LinearMap.add_apply,one_apply_eq_self,alN,mul_apply_eq_comp,hv,←hv',hy,gradeEmbed_add]

theorem transport_grade_comm {k:ℕ} (P:FockOp n)
    (hP:∀ x:Form (2*n) k,∃ y:Form (2*n) k,(alN P+1) (gradeEmbed x)=gradeEmbed y) :
    gradeProject (2*n) k*(alN P+1)=(alN P+1)*gradeProject (2*n) k := by
  let Q:=gradeProject (2*n) k
  let N:=alN P+1
  have hN (x y:PlaneFock n):Inner.inner ℂ (N x) y=Inner.inner ℂ x (N y):=by
    change Inner.inner ℂ ((alN P+1) x) y=Inner.inner ℂ x ((alN P+1) y)
    simp only [LinearMap.add_apply,one_apply_eq_self,inner_add_left,inner_add_right]
    have hh:(alN P).IsSymmetric:=by unfold alN; rw [LinearMap.star_eq_adjoint]; exact LinearMap.isSymmetric_adjoint_mul_self _
    rw [hh x y]
  have hfix (x:PlaneFock n):Q (N (Q x))=N (Q x):=by
    change gradeProject (2*n) k ((alN P+1) (gradeEmbed (fun S:DetIndex (2*n) k=>x S.val)))=_
    obtain ⟨v,hv⟩:=hP (fun S:DetIndex (2*n) k=>x S.val)
    change _=(alN P+1) (gradeEmbed (fun S:DetIndex (2*n) k=>x S.val))
    rw [hv,gradeProject_fix]
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  change Inner.inner ℂ (Q (N x)) y=Inner.inner ℂ (N (Q x)) y
  calc
    _ = Inner.inner ℂ (N x) (Q y):=gradeProject_symm _ _
    _ = Inner.inner ℂ x (N (Q y)):=hN _ _
    _ = Inner.inner ℂ x (Q (N (Q y))):=congrArg (Inner.inner ℂ x) (hfix y).symm
    _ = Inner.inner ℂ (Q x) (N (Q y)):=(gradeProject_symm _ _).symm
    _ = Inner.inner ℂ (N (Q x)) (Q y):=(hN _ _).symm
    _ = Inner.inner ℂ (Q (N (Q x))) y:=(gradeProject_symm _ _).symm
    _ = _:=by rw [hfix]

theorem transportPolar_raise_grade {k:ℕ} (w:Form (2*n) 2) (R:ℝ) (x:Form (2*n) k) :
    ∃ y:Form (2*n) (2+k), transportPolar (transportP w R) (gradeEmbed x)=gradeEmbed y := by
  let P:=transportP w R
  let z:=transportAbsInv P (gradeEmbed x)
  have hc:=spectralDiag_commutes_operator P (gradeProject (2*n) k) (fun q=>(Real.sqrt (q-1))⁻¹)
    (transport_grade_comm P (transport_raise_gram_grade w R))
  have hz:gradeProject (2*n) k z=z:=by
    have h:=congrArg (fun M:FockOp n=>M (gradeEmbed x)) hc
    change gradeProject (2*n) k z=transportAbsInv P (gradeProject (2*n) k (gradeEmbed x)) at h
    rw [gradeProject_fix] at h
    exact h
  let v:Form (2*n) k:=fun S=>z S.val
  have hv:gradeEmbed v=z:=hz
  obtain ⟨y,hy⟩:=transport_raise_grade w R v
  refine ⟨y,?_⟩
  change P z=gradeEmbed y
  rw [←hv]
  exact hy
end
end YangEvenCuts
