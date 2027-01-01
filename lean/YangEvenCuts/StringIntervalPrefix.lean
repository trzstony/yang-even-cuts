import YangEvenCuts.StringIntervalScalar
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 800000
variable {n:ℕ}

noncomputable def stringPrefixNorm (v:Form (2*n) 2) (p:ℕ) (x:PlaneFock n) (k:ℕ):ℝ:=
  ‖stringMap v p k x‖

noncomputable def stringPrefixState (v:Form (2*n) 2) (p:ℕ) (x:PlaneFock n) (k:ℕ):PlaneFock n:=
    ((stringPrefixNorm v p x k:ℂ)⁻¹) • stringMap v p k x

theorem stringPrefix_nonincreasing (v:Form (2*n) 2) (hv:IsUnit v) (p:ℕ) (x:PlaneFock n)
    (hx:x∈stringGrade n p) (i j:ℕ) (hij:i≤j) (hj:p+j≤n):
    stringPrefixNorm v p x j≤stringPrefixNorm v p x i:=by
  induction j with
  | zero=>rw [show i=0 by omega]
  | succ j ih=>
    by_cases h:i=j+1
    · subst i; rfl
    have H:stringPrefixNorm v p x (j+1)≤stringPrefixNorm v p x j:=by
      unfold stringPrefixNorm
      rw [stringMap,mul_apply_eq_comp]
      exact stringStep_contraction_grade v hv (p+j) (by omega) _ (stringMap_grade v p j x hx)
    exact H.trans (ih (by omega) (by omega))

theorem stringPrefix_state_grade (v:Form (2*n) 2) (p i:ℕ) (x:PlaneFock n) (hx:x∈stringGrade n p):
    stringPrefixState v p x i∈stringGrade n (p+i):=
  (stringGrade n (p+i)).smul_mem _ (stringMap_grade v p i x hx)

theorem stringPrefix_state_unit (v:Form (2*n) 2) (p i:ℕ) (x:PlaneFock n)
    (hi:0<stringPrefixNorm v p x i):‖stringPrefixState v p x i‖=1:=by
  unfold stringPrefixState
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hi]
  exact inv_mul_cancel₀ hi.ne'

theorem stringPrefix_step_norm (v:Form (2*n) 2) (p i:ℕ) (x:PlaneFock n)
    (hi:0<stringPrefixNorm v p x i):
    ‖stringStep v (p+i) (stringPrefixState v p x i)‖=
      stringPrefixNorm v p x (i+1)/stringPrefixNorm v p x i:=by
  unfold stringPrefixState
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hi]
  conv_rhs => unfold stringPrefixNorm
  rw [stringMap,mul_apply_eq_comp,div_eq_mul_inv,mul_comm]
  rfl

theorem stringPrefix_prod (v:Form (2*n) 2) (hv:IsUnit v) (p k:ℕ) (h:p+k≤n)
    (x:PlaneFock n) (hx:x∈stringGrade n p) (hx1:‖x‖=1)
    (hk:0<stringPrefixNorm v p x k):
    ∏ i∈Finset.range k,‖stringStep v (p+i) (stringPrefixState v p x i)‖^2=
      (stringPrefixNorm v p x k)^2:=by
  induction k with
  | zero=>simp [stringPrefixNorm,stringMap,hx1]
  | succ k ih=>
    have H:=stringPrefix_nonincreasing v hv p x hx k (k+1) (by omega) h
    have hprev:=hk.trans_le H
    rw [Finset.prod_range_succ,ih (by omega) hprev,stringPrefix_step_norm v p k x hprev]
    field_simp [hprev.ne']
    <;> ring

theorem stringPrefix_select (v:Form (2*n) 2) (hv:IsUnit v) (p k:ℕ) (h:p+k≤n) (hk0:0<k)
    (x:PlaneFock n) (hx:x∈stringGrade n p) (hx1:‖x‖=1)
    (hk:0<stringPrefixNorm v p x k):
    ∃ i<k,1-‖stringStep v (p+i) (stringPrefixState v p x i)‖^2≤
      -Real.log ((stringPrefixNorm v p x k)^2)/(k:ℝ):=by
  let a:=fun i=>‖stringStep v (p+i) (stringPrefixState v p x i)‖^2
  have ha:∀ i<k,0<a i:=by
    intro i hi
    have h1:=hk.trans_le (stringPrefix_nonincreasing v hv p x hx i k hi.le h)
    have h2:=hk.trans_le (stringPrefix_nonincreasing v hv p x hx (i+1) k (by omega) h)
    unfold a
    rw [stringPrefix_step_norm v p i x h1]
    positivity
  obtain ⟨i,hi,HH⟩:=string_loss_select k hk0 a ha
  rw [show (∏ i∈Finset.range k,a i)=(stringPrefixNorm v p x k)^2 from stringPrefix_prod v hv p k h x hx hx1 hk] at HH
  exact ⟨i,hi,HH⟩

end YangEvenCuts
