import YangEvenCuts.StringArea
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 850000
variable {n:ℕ}

noncomputable def stringGradeMap (n p:ℕ):Form (2*n) (2*p)→ₗ[ℂ] PlaneFock n where
  toFun:=gradeEmbed
  map_add':=gradeEmbed_add
  map_smul':=gradeEmbed_smul

noncomputable def stringGrade (n p:ℕ):Submodule ℂ (PlaneFock n):=(stringGradeMap n p).range

theorem stringGrade_mem (p:ℕ) (x:PlaneFock n):x∈stringGrade n p↔∃ u:Form (2*n) (2*p),gradeEmbed u=x:=Iff.rfl

theorem stringGrade_embed (p:ℕ) (u:Form (2*n) (2*p)):gradeEmbed u∈stringGrade n p:=
  (stringGrade_mem _ _).mpr ⟨u,rfl⟩

theorem stringStep_grade (v:Form (2*n) 2) (p:ℕ) (x:PlaneFock n) (hx:x∈stringGrade n p):
    stringStep v p x∈stringGrade n (p+1):=by
  obtain ⟨u,rfl⟩:=(stringGrade_mem _ _).mp hx
  apply (stringGrade_mem _ _).mpr
  refine ⟨((Real.sqrt (pairKappa n (p+1)):ℂ)⁻¹) • regrade (by omega) (wedge v u),?_⟩
  rw [gradeEmbed_smul,gradeEmbed_regrade,←twoForm_creation_grade,stringStep_apply]

theorem stringMap_grade (v:Form (2*n) 2) (p k:ℕ) (x:PlaneFock n) (hx:x∈stringGrade n p):
    stringMap v p k x∈stringGrade n (p+k):=by
  induction k with
  | zero=>simpa [stringMap] using hx
  | succ k ih=>rw [stringMap,mul_apply_eq_comp,←Nat.add_assoc]; exact stringStep_grade v (p+k) _ ih

theorem stringStep_contraction_grade (v:Form (2*n) 2) (hv:IsUnit v) (p:ℕ) (hp:p<n) (x:PlaneFock n) (hx:x∈stringGrade n p):
    ‖stringStep v p x‖≤‖x‖:=by
  obtain ⟨u,rfl⟩:=(stringGrade_mem _ _).mp hx
  exact stringStep_contraction v hv p hp u

theorem stringMap_contraction (v:Form (2*n) 2) (hv:IsUnit v) (p k:ℕ) (h:p+k≤n)
    (x:PlaneFock n) (hx:x∈stringGrade n p):‖stringMap v p k x‖≤‖x‖:=by
  induction k with
  | zero=>simp [stringMap]
  | succ k ih=>
    rw [stringMap,mul_apply_eq_comp]
    exact (stringStep_contraction_grade v hv (p+k) (by omega) _ (stringMap_grade v p k x hx)).trans (ih (by omega))

noncomputable def stringSecondStep (n p:ℕ):ℝ:=(n:ℝ)*p/(((n:ℝ)-1)*((p:ℝ)+1))

theorem stringSecondStep_nonneg (n p:ℕ) (hn:2≤n):0≤stringSecondStep n p:=by
  unfold stringSecondStep
  have H:(2:ℝ)≤n:=by exact_mod_cast hn
  positivity [show 0≤(n:ℝ)-1 by linarith]

theorem stringStep_area (v:Form (2*n) 2) (hv:IsUnit v) (hn:2≤n) (p:ℕ) (hp:p<n)
    (x y:PlaneFock n) (hx:x∈stringGrade n p) (hy:y∈stringGrade n p):
    stringArea (stringStep v p x) (stringStep v p y)≤stringSecondStep n p*stringArea x y:=by
  apply stringArea_map_bound (stringStep v p) (stringGrade n p) (subsetPowerF v p) _ (stringSecondStep_nonneg n p hn) _ _ x y hx hy
  · exact stringStep_contraction_grade v hv p hp
  · intro z hz ho
    obtain ⟨u,rfl⟩:=(stringGrade_mem _ _).mp hz
    exact stringStep_second v hv hn p hp u ho

noncomputable def stringAreaFactor (n p:ℕ):ℕ→ℝ
  | 0=>1
  | k+1=>stringAreaFactor n p k*stringSecondStep n (p+k)

theorem stringAreaFactor_nonneg (n p k:ℕ) (hn:2≤n):0≤stringAreaFactor n p k:=by
  induction k with
  | zero=>simp [stringAreaFactor]
  | succ k ih=>exact mul_nonneg ih (stringSecondStep_nonneg n _ hn)

theorem stringMap_area_factor (v:Form (2*n) 2) (hv:IsUnit v) (hn:2≤n) (p k:ℕ) (h:p+k≤n)
    (x y:PlaneFock n) (hx:x∈stringGrade n p) (hy:y∈stringGrade n p):
    stringArea (stringMap v p k x) (stringMap v p k y)≤stringAreaFactor n p k*stringArea x y:=by
  induction k with
  | zero=>simp [stringMap,stringAreaFactor]
  | succ k ih=>
    rw [stringMap,mul_apply_eq_comp,mul_apply_eq_comp,stringAreaFactor]
    have H:=stringStep_area v hv hn (p+k) (by omega) _ _ (stringMap_grade v p k x hx) (stringMap_grade v p k y hy)
    refine H.trans ?_
    calc
      _≤ stringSecondStep n (p+k)*(stringAreaFactor n p k*stringArea x y):=
        mul_le_mul_of_nonneg_left (ih (by omega)) (stringSecondStep_nonneg n _ hn)
      _=_:=by ring

noncomputable def stringB (n p k:ℕ):ℝ:=((n:ℝ)/((n:ℝ)-1))^k*(p:ℝ)/((p:ℝ)+k)

theorem stringAreaFactor_eq (n p k:ℕ) (hn:2≤n) (hp:0<p+k):stringAreaFactor n p k=stringB n p k:=by
  have hN:(n:ℝ)-1≠0:=by
    have H:(2:ℝ)≤n:=by exact_mod_cast hn
    linarith
  induction k with
  | zero=>
    have hP:(p:ℝ)≠0:=by exact_mod_cast (show p≠0 by omega)
    simp [stringAreaFactor,stringB,hP]
  | succ k ih=>
    by_cases h:p+k=0
    · have hp0:p=0:=by omega
      have hk:k=0:=by omega
      subst p; subst k
      simp [stringAreaFactor,stringB,stringSecondStep]
    · rw [stringAreaFactor,ih (by omega)]
      unfold stringSecondStep stringB
      push_cast
      rw [pow_succ]
      have H:((p:ℝ)+k)≠0:=by exact_mod_cast (show p+k≠0 by exact h)
      have H':((p:ℝ)+k+1)≠0:=by positivity
      field_simp [H,H',hN]
      <;> ring

theorem stringMap_area (v:Form (2*n) 2) (hv:IsUnit v) (hn:2≤n) (p k:ℕ) (h:p+k≤n) (hp:0<p+k)
    (x y:PlaneFock n) (hx:x∈stringGrade n p) (hy:y∈stringGrade n p):
    stringArea (stringMap v p k x) (stringMap v p k y)≤stringB n p k*stringArea x y:=by
  rw [←stringAreaFactor_eq n p k hn hp]
  exact stringMap_area_factor v hv hn p k h x y hx hy

end YangEvenCuts
