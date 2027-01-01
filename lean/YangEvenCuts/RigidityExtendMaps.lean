import YangEvenCuts.RigiditySeparatedAssembly
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

noncomputable def rigidityExtMap (Q:PlaneFock n) (D:ℝ):FockOp n:=
  ((D:ℂ)⁻¹) • wedgeFockRight Q

theorem rigidityExtMap_apply (Q x:PlaneFock n) (D:ℝ):
    rigidityExtMap Q D x=((D:ℂ)⁻¹) • wedgeFock Q x:=rfl

theorem rigidityIndex_smul (j:ℕ) (a:ℂ) (x:PlaneFock n):
    rigidityIndex j (a • x)=a • rigidityIndex j x:=by
  ext S
  simp only [rigidityIndex_apply,PiLp.smul_apply,smul_eq_mul]
  split_ifs <;> simp

theorem rigidityExtMap_index (q j:ℕ) (Q x:PlaneFock n) (D:ℝ) (hQ:sectorPairedSupport q Q):
    rigidityIndex j (rigidityExtMap Q D x)=rigidityExtMap Q D (rigidityIndex j x):=by
  rw [rigidityExtMap_apply,rigidityExtMap_apply,rigidityIndex_smul,rigidityIndex_wedge j q Q x hQ]

theorem rigidityExtMap_adjoint_index (q j:ℕ) (Q z:PlaneFock n) (D:ℝ) (hQ:sectorPairedSupport q Q):
    rigidityIndex j (star (rigidityExtMap Q D) z)=star (rigidityExtMap Q D) (rigidityIndex j z):=by
  apply ext_inner_right ℂ
  intro x
  simp only [LinearMap.star_eq_adjoint]
  rw [rigidityIndex_inner_self,LinearMap.adjoint_inner_left,←rigidityExtMap_index q j Q x D hQ,←rigidityIndex_inner_self,LinearMap.adjoint_inner_left]

theorem rigidityGrade_smul (p:ℕ) (a:ℂ) (x:PlaneFock n) (hx:sectorGradeSupport p x):
    sectorGradeSupport p (a • x):=by
  intro S hS
  apply hx S
  intro H
  exact hS (by simp [PiLp.smul_apply,H])

theorem rigidityGrade_sub (p:ℕ) (x y:PlaneFock n) (hx:sectorGradeSupport p x) (hy:sectorGradeSupport p y):
    sectorGradeSupport p (x-y):=by
  intro S hS
  by_contra H
  have Hx:x S=0:=by by_contra h; exact H (hx S h)
  have Hy:y S=0:=by by_contra h; exact H (hy S h)
  exact hS (by simp [PiLp.sub_apply,Hx,Hy])

theorem rigidityExtMap_grade (q p:ℕ) (Q x:PlaneFock n) (D:ℝ)
    (hQ:sectorPairedSupport q Q) (hx:sectorGradeSupport p x):
    sectorGradeSupport (q+p) (rigidityExtMap Q D x):=
  rigidityGrade_smul (q+p) _ _ (rigidityWedge_grade q p Q x (sectorPairedSupport_grade q Q hQ) hx)

theorem rigidityExtMap_adjoint_grade (q p:ℕ) (Q z:PlaneFock n) (D:ℝ)
    (hQ:sectorPairedSupport q Q) (hz:sectorGradeSupport (p+q) z):
    sectorGradeSupport p (star (rigidityExtMap Q D) z):=by
  intro S hS
  by_contra H
  rw [←fockDelta_inner_left S,LinearMap.star_eq_adjoint,←LinearMap.adjoint_inner_left,LinearMap.adjoint_adjoint] at hS
  apply hS
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro T hT
  by_cases h:z T=0
  · simp [h]
  · have HT:=hz T h
    have h0:wedgeFock Q (fockDelta S) T=0:=by
      rw [sector_wedgeFock_powerset]
      apply Finset.sum_eq_zero
      intro V hV
      by_cases hQV:Q V=0
      · simp [hQV]
      have hVc:=sectorPairedSupport_grade q Q hQ V hQV
      rw [fockDelta_apply,if_neg (by
        intro hEq
        have hh:=Finset.card_union_of_disjoint (Finset.disjoint_sdiff (s:=V) (t:=T))
        rw [Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hV),hEq,hVc,HT] at hh
        omega),mul_zero]
    simp [rigidityExtMap_apply,PiLp.smul_apply,h0]

theorem rigiditySubsetQ_paired (t:Fin n→ℝ) (q:ℕ):
    sectorPairedSupport q (subsetQ t q):=by
  intro S hS
  by_contra! H
  have HC:S.card=2*q:=by by_contra H'; exact hS (subsetQ_grade t q S H')
  apply hS
  apply subsetQ_nonpaired
  intro I hI
  exact H I (by rw [←hI,pairCoords_card] at HC; omega) hI.symm

theorem rigidityExtMap_string (t:Fin n→ℝ) (p q:ℕ):
    rigidityExtMap (subsetQ t q) (Real.sqrt (yang q p (n-p-q)))=
      stringNormalizedWedge (inversePairForm (fun i=>Real.sqrt (t i))) p q:=rfl

theorem rigidityExtMap_commute (q:ℕ) (Q E y:PlaneFock n) (D:ℝ)
    (hQ:sectorPairedSupport q Q):
    wedgeFock E (rigidityExtMap Q D y)=((D:ℂ)⁻¹) • wedgeFock (wedgeFock Q E) y:=by
  rw [rigidityExtMap_apply,wedgeFock_smul_right,←wedgeFock_assoc,←wedgeFock_even_comm_all Q E
    (sectorGradeSupport_even q Q (sectorPairedSupport_grade q Q hQ))] -- swap only after associating

theorem rigidityExtMap_adj_inner (q:ℕ) (Q E y z:PlaneFock n) (D:ℝ)
    (hQ:sectorPairedSupport q Q):
    Inner.inner ℂ (star (rigidityExtMap Q D) z) (wedgeFock E y)=
      ((D:ℂ)⁻¹)*Inner.inner ℂ z (wedgeFock (wedgeFock Q E) y):=by
  rw [LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_left,rigidityExtMap_apply,inner_smul_right,←wedgeFock_assoc]

end YangEvenCuts
