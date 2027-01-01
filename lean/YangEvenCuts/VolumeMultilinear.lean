import YangEvenCuts.Statements
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Exact multilinearity of the determinant-coordinate exterior product
and the three-slot volume used in the Hessian argument. -/
namespace YangEvenCuts
open scoped BigOperators

theorem wedge_add_left {d k l:ℕ} (x x':Form d k) (y:Form d l) :
    wedge (x+x') y=wedge x y+wedge x' y := by
  funext K
  simp only [wedge,Pi.add_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro I _
  apply Finset.sum_congr rfl; intro J _
  split_ifs <;> ring

theorem wedge_add_right {d k l:ℕ} (x:Form d k) (y y':Form d l) :
    wedge x (y+y')=wedge x y+wedge x y' := by
  funext K
  simp only [wedge,Pi.add_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro I _
  apply Finset.sum_congr rfl; intro J _
  split_ifs <;> ring

theorem wedge_smul_left {d k l:ℕ} (a:ℂ) (x:Form d k) (y:Form d l) :
    wedge (a • x) y=a • wedge x y := by
  funext K
  simp only [wedge,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro I _
  apply Finset.sum_congr rfl; intro J _
  split_ifs <;> ring

theorem wedge_smul_right {d k l:ℕ} (a:ℂ) (x:Form d k) (y:Form d l) :
    wedge x (a • y)=a • wedge x y := by
  funext K
  simp only [wedge,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro I _
  apply Finset.sum_congr rfl; intro J _
  split_ifs <;> ring

theorem regrade_add {d k l:ℕ} (h:k=l) (x y:Form d k) :
    regrade h (x+y)=regrade h x+regrade h y := by subst l; rfl

theorem regrade_smul {d k l:ℕ} (h:k=l) (a:ℂ) (x:Form d k) :
    regrade h (a • x)=a • regrade h x := by subst l; rfl

theorem topCoefficient_add {d:ℕ} (x y:Form d d) :
    topCoefficient (x+y)=topCoefficient x+topCoefficient y := by
  simp [topCoefficient,Finset.sum_add_distrib]

theorem topCoefficient_smul {d:ℕ} (a:ℂ) (x:Form d d) :
    topCoefficient (a • x)=a*topCoefficient x := by
  simp [topCoefficient,Finset.mul_sum]

section
variable {r s t:ℕ}
local notation "X" => Form (2*(r+s+t)) (2*r)
local notation "Y" => Form (2*(r+s+t)) (2*s)
local notation "Z" => Form (2*(r+s+t)) (2*t)

theorem volume3_add₁ (x x':X) (y:Y) (z:Z) :
    volume3 (x+x') y z=volume3 x y z+volume3 x' y z := by
  simp only [volume3,wedge_add_left,regrade_add,topCoefficient_add]

theorem volume3_add₂ (x:X) (y y':Y) (z:Z) :
    volume3 x (y+y') z=volume3 x y z+volume3 x y' z := by
  simp only [volume3,wedge_add_right,wedge_add_left,regrade_add,topCoefficient_add]

theorem volume3_add₃ (x:X) (y:Y) (z z':Z) :
    volume3 x y (z+z')=volume3 x y z+volume3 x y z' := by
  simp only [volume3,wedge_add_right,regrade_add,topCoefficient_add]

theorem volume3_smul₁ (a:ℂ) (x:X) (y:Y) (z:Z) :
    volume3 (a • x) y z=a*volume3 x y z := by
  simp only [volume3,wedge_smul_left,regrade_smul,topCoefficient_smul]

theorem volume3_smul₂ (a:ℂ) (x:X) (y:Y) (z:Z) :
    volume3 x (a • y) z=a*volume3 x y z := by
  simp only [volume3,wedge_smul_right,wedge_smul_left,regrade_smul,topCoefficient_smul]

theorem volume3_smul₃ (a:ℂ) (x:X) (y:Y) (z:Z) :
    volume3 x y (a • z)=a*volume3 x y z := by
  simp only [volume3,wedge_smul_right,regrade_smul,topCoefficient_smul]

end
end YangEvenCuts
