import YangEvenCuts.SectorColorSigns
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 650000
variable {n:ℕ}

noncomputable def sectorTwirlY (d e:Bool):ℂ:=if d then star (sectorRoot e) else sectorRoot e
noncomputable def sectorTwirlZ (d e:Bool):ℂ:=if d then sectorRoot e else star (sectorRoot e)

theorem sectorTwirlY_norm (d e:Bool):‖sectorTwirlY d e‖=1:=by cases d <;> simp [sectorTwirlY,norm_star,sectorRoot_norm]
theorem sectorTwirlZ_norm (d e:Bool):‖sectorTwirlZ d e‖=1:=by cases d <;> simp [sectorTwirlZ,norm_star,sectorRoot_norm]

theorem sectorColorTwirl_local (X Y Z color:Prop) (e:Bool)
    [Decidable X] [Decidable Y] [Decidable Z] [Decidable color]
    (h:(X→Y∨Z)∧(Y→X∨Z)∧(Z→X∨Y)∧¬(X∧Y∧Z)):
    (if X then sectorRoot e else 1)*
    (if Y then sectorTwirlY (decide color) e else 1)*
    (if Z then sectorTwirlZ (decide color) e else 1)=
      if (X∧Y∧¬color)∨(X∧Z∧color) then sectorSign e else 1:=by
  by_cases hx:X <;> by_cases hy:Y <;> by_cases hz:Z <;> by_cases hc:color <;>
    simp_all only [if_true,if_false,decide_true,decide_false,sectorTwirlY,sectorTwirlZ, Bool.false_eq_true, eq_self, true_and, false_and, and_true, and_false, false_or, true_or, or_false, or_true, not_true_eq_false, not_false_eq_true, imp_true_iff, false_implies, true_implies, sectorRoot_sq,sectorRoot_conj_sq,sectorRoot_mul_conj,sectorRoot_conj_mul,one_mul,mul_one]

noncomputable def sectorTwirl (f:Fin n→ℂ) (x:PlaneFock n):PlaneFock n:=
  WithLp.toLp 2 (fun S=>(∏ i∈sectorSinglesPlanes S,f i)*x S)

theorem sectorTwirl_apply (f:Fin n→ℂ) (x:PlaneFock n) (S:Finset (Fin (2*n))):
    sectorTwirl f x S=(∏ i∈sectorSinglesPlanes S,f i)*x S:=rfl

theorem sectorTwirl_norm (f:Fin n→ℂ) (hf:∀ i,‖f i‖=1) (x:PlaneFock n):‖sectorTwirl f x‖^2=‖x‖^2:=by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro S hS
  rw [sectorTwirl_apply,norm_mul,norm_prod]
  simp [hf]

theorem sectorTwirl_pure (f:Fin n→ℂ) (x:PlaneFock n) (j:ℕ) (hx:sectorPure j x):sectorPure j (sectorTwirl f x):=by
  intro S h
  apply hx
  intro H
  exact h (by rw [sectorTwirl_apply,H,mul_zero])

theorem sectorColor_twirl_factor (D X Y Z:Finset (Fin n)) (e:Fin n→Bool)
    (h:∀ i:Fin n,(i∈X→i∈Y∨i∈Z)∧(i∈Y→i∈X∨i∈Z)∧(i∈Z→i∈X∨i∈Y)∧¬(i∈X∧i∈Y∧i∈Z)):
    (∏ i∈X,sectorRoot (e i))*(∏ i∈Y,sectorTwirlY (decide (i∈D)) (e i))*
      (∏ i∈Z,sectorTwirlZ (decide (i∈D)) (e i))=
      ∏ i∈((X∩Y)\D)∪((X∩Z)∩D),sectorSign (e i):=by
  classical
  have hX:(∏ i∈X,sectorRoot (e i))=∏ i:Fin n,if i∈X then sectorRoot (e i) else 1:=by rw [←Finset.prod_filter]; simp
  have hY:(∏ i∈Y,sectorTwirlY (decide (i∈D)) (e i))=∏ i:Fin n,if i∈Y then sectorTwirlY (decide (i∈D)) (e i) else 1:=by rw [←Finset.prod_filter]; simp
  have hZ:(∏ i∈Z,sectorTwirlZ (decide (i∈D)) (e i))=∏ i:Fin n,if i∈Z then sectorTwirlZ (decide (i∈D)) (e i) else 1:=by rw [←Finset.prod_filter]; simp
  rw [hX,hY,hZ,←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  let F:=((X∩Y)\D)∪((X∩Z)∩D)
  have hF:(∏ i∈F,sectorSign (e i))=∏ i:Fin n,if i∈F then sectorSign (e i) else 1:=by rw [←Finset.prod_filter]; simp
  change _=∏ i∈F,sectorSign (e i)
  rw [hF]
  apply Finset.prod_congr rfl
  intro i hi
  -- Resolve the forbidden predicate without rewriting dependent decisions.
  have H:=sectorColorTwirl_local (i∈X) (i∈Y) (i∈Z) (i∈D) (e i) (h i)
  have hcond:i∈F↔(i∈X∧i∈Y∧i∉D)∨(i∈X∧i∈Z∧i∈D):=by
    unfold F
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  rw [H]
  by_cases hh:i∈F
  · rw [if_pos hh,if_pos (hcond.mp hh)]
  · rw [if_neg hh,if_neg (fun H=>hh (hcond.mpr H))]

end YangEvenCuts
