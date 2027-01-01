import YangEvenCuts.WeightedWedgeHomogeneous

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wedgeFock_apply (x y:Reused.Fk (Fin d)) (S:Finset (Fin d)) :
    wedgeFock x y S=∑ I:Finset (Fin d),∑ J:Finset (Fin d),wedgeKernel I J S*x I*y J := rfl

noncomputable def wedgeFockRight (x:Reused.Fk (Fin d)) :
    Reused.Fk (Fin d)→ₗ[ℂ] Reused.Fk (Fin d) where
  toFun y:=wedgeFock x y
  map_add' y z:=by
    ext S
    simp only [wedgeFock_apply,PiLp.add_apply,Finset.sum_add_distrib,mul_add]
  map_smul' a y:=by
    ext S
    simp only [wedgeFock_apply,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I hI
    apply Finset.sum_congr rfl
    intro J hJ
    ring

noncomputable def wedgeFockLeft (y:Reused.Fk (Fin d)) :
    Reused.Fk (Fin d)→ₗ[ℂ] Reused.Fk (Fin d) where
  toFun x:=wedgeFock x y
  map_add' x z:=by
    ext S
    simp only [wedgeFock_apply,PiLp.add_apply,Finset.sum_add_distrib,mul_add,add_mul]
  map_smul' a x:=by
    ext S
    simp only [wedgeFock_apply,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I hI
    apply Finset.sum_congr rfl
    intro J hJ
    ring

theorem wedgeFock_sum_left {α:Type*} (s:Finset α) (x:α→Reused.Fk (Fin d)) (y:Reused.Fk (Fin d)) :
    wedgeFock (∑ i∈s,x i) y=∑ i∈s,wedgeFock (x i) y := map_sum (wedgeFockLeft y) x s

theorem wedgeFock_sum_right {α:Type*} (s:Finset α) (x:Reused.Fk (Fin d)) (y:α→Reused.Fk (Fin d)) :
    wedgeFock x (∑ i∈s,y i)=∑ i∈s,wedgeFock x (y i) := map_sum (wedgeFockRight x) y s

theorem wedgeFock_smul_left (a:ℂ) (x y:Reused.Fk (Fin d)) :
    wedgeFock (a • x) y=a • wedgeFock x y := (wedgeFockLeft y).map_smul a x

theorem wedgeFock_smul_right (a:ℂ) (x y:Reused.Fk (Fin d)) :
    wedgeFock x (a • y)=a • wedgeFock x y := (wedgeFockRight x).map_smul a y

theorem wedgeFock_zero_left (y:Reused.Fk (Fin d)) :
    wedgeFock 0 y=0 := (wedgeFockLeft y).map_zero

theorem wedgeFock_zero_right (x:Reused.Fk (Fin d)) :
    wedgeFock x 0=0 := (wedgeFockRight x).map_zero

end
end YangEvenCuts
