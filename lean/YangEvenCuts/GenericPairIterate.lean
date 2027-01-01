import YangEvenCuts.GenericPairCAR

/-! Dimension-free iterated pair commutator bound for arbitrary
orthonormal CAR frames (not just the coordinate frame). -/
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {n : ℕ} (a : Fin (2*n) → EndOp E) (h : Reused.CAR a)

noncomputable def gpLower (i : Fin n) := a (oddCoord i)*a (evenCoord i)
noncomputable def gpJ (i : Fin n) := opComm (gpLower a i) (star (gpLower a i))
include h

theorem gpLower_sq (i : Fin n) : gpLower a i * gpLower a i = 0 :=
  car_pair_sq a h _ _

theorem gpLower_triple (i : Fin n) : gpLower a i * star (gpLower a i)*gpLower a i = gpLower a i :=
  car_pair_triple a h _ _ (even_ne_odd i i)

theorem gpLower_lower (i j : Fin n) :
    gpLower a i * gpLower a j = gpLower a j * gpLower a i := by
  unfold gpLower
  exact even_pair_commute _ _ _ _ (car_anti_neg a h _ _) (car_anti_neg a h _ _)
    (car_anti_neg a h _ _) (car_anti_neg a h _ _)

theorem gpLower_upper (i j : Fin n) (hne : i≠j) :
    gpLower a i * star (gpLower a j) = star (gpLower a j)*gpLower a i := by
  unfold gpLower
  rw [star_mul]
  apply even_pair_commute
  · exact car_mixed_neg a h _ _ (even_ne_odd j i).symm
  · exact car_mixed_neg a h _ _ (fun he => hne (oddCoord_injective n he))
  · exact car_mixed_neg a h _ _ (fun he => hne (evenCoord_injective n he))
  · exact car_mixed_neg a h _ _ (even_ne_odd i j)

theorem gpUpper_upper (i j : Fin n) :
    star (gpLower a i) * star (gpLower a j) = star (gpLower a j)*star (gpLower a i) := by
  simpa only [star_mul] using congrArg star (gpLower_lower a h j i)

theorem gpLower_J_same (i : Fin n) :
    opComm (gpLower a i) (gpJ a i) = (-2:ℂ) • gpLower a i := by
  let P := gpLower a i
  have hP := gpLower_sq a h i
  have ht := gpLower_triple a h i
  change opComm P (opComm P (star P)) = _
  unfold opComm
  calc
    _ = P*P*star P - (P*star P*P + P*star P*P) + star P*(P*P) := by noncomm_ring
    _ = _ := by rw [show P*P=0 from hP,show P*star P*P=P from ht]; simp [two_smul,P]

theorem gpUpper_J_same (i : Fin n) :
    opComm (star (gpLower a i)) (gpJ a i) = (2:ℂ) • star (gpLower a i) := by
  have hJ : star (gpJ a i) = gpJ a i := by simp [gpJ,opComm,star_sub,star_mul]
  have hh := congrArg star (gpLower_J_same a h i)
  simp only [opComm,star_sub,star_mul,hJ,star_smul] at hh
  have hh' : gpJ a i * star (gpLower a i) - star (gpLower a i) * gpJ a i =
      (-2:ℂ) • star (gpLower a i) := by simpa using hh
  rw [opComm,← neg_sub,hh']; simp

theorem gpLower_J_cross (i j : Fin n) (hne : i≠j) :
    opComm (gpLower a i) (gpJ a j)=0 := by
  have h1 : opComm (gpLower a i) (gpLower a j)=0 := by
    unfold opComm; rw [gpLower_lower a h,sub_self]
  have h2 : opComm (gpLower a i) (star (gpLower a j))=0 := by
    unfold opComm; rw [gpLower_upper a h i j hne,sub_self]
  unfold gpJ
  rw [show opComm (gpLower a i) (opComm (gpLower a j) (star (gpLower a j))) =
    opComm (gpLower a i) (gpLower a j*star (gpLower a j))-
      opComm (gpLower a i) (star (gpLower a j)*gpLower a j) by unfold opComm; noncomm_ring]
  simp [opComm_product_right,h1,h2]

theorem gpUpper_J_cross (i j : Fin n) (hne : i≠j) :
    opComm (star (gpLower a i)) (gpJ a j)=0 := by
  have hJ : star (gpJ a j)=gpJ a j := by simp [gpJ,opComm,star_sub,star_mul]
  have hh := congrArg star (gpLower_J_cross a h i j hne)
  simp only [opComm,star_sub,star_mul,hJ,star_zero] at hh
  rw [opComm,← neg_sub,hh,neg_zero]

omit h in
noncomputable def gpOp (j : Fin n) : PlaneKind → EndOp E
  | .lower => gpLower a j
  | .upper => star (gpLower a j)
  | .diag => gpJ a j

omit h in
noncomputable def gpLetter (j : Fin n) (u : Bool) : EndOp E :=
  gpOp a j (if u then .upper else .lower)

theorem gp_same_bracket (j : Fin n) (u : Bool) (p : PlaneKind) :
    opComm (gpLetter a j u) (gpOp a j p) =
      (bracketStep u p).1 • gpOp a j (bracketStep u p).2 := by
  cases u <;> cases p <;>
    simp [gpLetter,gpOp,bracketStep,gpLower_J_same a h,gpUpper_J_same a h]
  all_goals simp [gpJ,opComm] <;> noncomm_ring

theorem gp_cross_bracket (i j : Fin n) (hne:i≠j) (u : Bool) (p : PlaneKind) :
    opComm (gpLetter a i u) (gpOp a j p)=0 := by
  cases u <;> cases p <;> simp only [gpLetter,gpOp,Bool.false_eq_true,if_false,if_true]
  · unfold opComm; rw [gpLower_lower a h,sub_self]
  · unfold opComm; rw [gpLower_upper a h i j hne,sub_self]
  · exact gpLower_J_cross a h i j hne
  · unfold opComm; rw [gpLower_upper a h j i hne.symm,sub_self]
  · unfold opComm; rw [gpUpper_upper a h,sub_self]
  · exact gpUpper_J_cross a h i j hne

theorem gpOp_contraction (j : Fin n) (p : PlaneKind) (x:E) :
    ‖gpOp a j p x‖≤‖x‖ := by
  cases p with
  | lower =>
    simp only [gpOp,gpLower,mul_apply_eq_comp]
    exact (car_ann_contraction a h _ _).trans (car_ann_contraction a h _ _)
  | upper =>
    simp only [gpOp,gpLower,star_mul,mul_apply_eq_comp]
    exact (car_cre_contraction a h _ _).trans (car_cre_contraction a h _ _)
  | diag => exact car_pairJ_contraction a h _ _ (even_ne_odd j j) _

omit h in
noncomputable def gpWeighted (b : Fin n → ℝ) : EndOp E :=
  ∑ j, (b j : ℂ) • gpLower a j

omit h in
noncomputable def gpWeightedLetter (b : Fin n → ℝ) (u : Bool) : EndOp E :=
  ∑ j, (b j : ℂ) • gpLetter a j u

omit h in
theorem gpWeightedLetter_eq (b : Fin n → ℝ) (u : Bool) :
    gpWeightedLetter a b u=alLetter (gpWeighted a b) u := by
  cases u <;> simp [gpWeightedLetter,gpLetter,gpOp,gpWeighted,alLetter,star_sum,star_smul]

theorem gp_weighted_bracket (b : Fin n → ℝ) (c : Fin n → ℂ) (u : Bool) (p : PlaneKind) :
    opComm (gpWeightedLetter a b u) (∑ j, c j • gpOp a j p) =
      ∑ j, ((b j : ℂ)*c j*(bracketStep u p).1) • gpOp a j (bracketStep u p).2 := by
  classical
  unfold gpWeightedLetter opComm
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [show (∑ j : Fin n, ∑ i : Fin n, ((b i : ℂ) • gpLetter a i u) * (c j • gpOp a j p)) =
      ∑ i : Fin n, ∑ j : Fin n, ((b i : ℂ) • gpLetter a i u) * (c j • gpOp a j p) from Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp only [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm (c i) (b i : ℂ),← smul_sub]
    change ((b i:ℂ)*c i) • opComm (gpLetter a i u) (gpOp a i p) = _
    rw [gp_same_bracket a h,smul_smul]
  · intro j _ hj
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm (c j) (b i : ℂ),← smul_sub]
    change ((b i:ℂ)*c j) • opComm (gpLetter a i u) (gpOp a j p)=0
    rw [gp_cross_bracket a h i j hj.symm,smul_zero]
  · simp

theorem gp_iter_formula (b : Fin n → ℝ) (us : List Bool) :
    alIter (gpWeighted a b) us =
      ∑ j, ((b j:ℂ)^(us.length+2)*(iterState us).1) • gpOp a j (iterState us).2 := by
  induction us with
  | nil =>
    simp only [alIter,alJ,iterState,List.length_nil,zero_add,mul_one]
    have hu : star (gpWeighted a b) = ∑ j, (b j:ℂ) • gpOp a j .upper := by
      simp [gpWeighted,gpOp,star_sum,star_smul]
    rw [hu]
    change opComm (alLetter (gpWeighted a b) false) _ = _
    rw [← gpWeightedLetter_eq a b false,gp_weighted_bracket a h]
    simp [bracketStep,pow_two]
  | cons u us ih =>
    rw [alIter,← gpWeightedLetter_eq a b u,ih,gp_weighted_bracket a h]
    simp only [iterState,List.length_cons]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [show us.length+1+2=us.length+2+1 by omega,pow_succ]
    ring

theorem gp_iter_bound (b : Fin n → ℝ) (hb : ∑ j, b j^2=1) (us : List Bool) (x:E) :
    ‖alIter (gpWeighted a b) us x‖≤2^us.length*‖x‖ := by
  rw [gp_iter_formula a h,LinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, (b j)^2*(2^us.length*‖x‖) := by
      apply Finset.sum_le_sum
      intro j _
      simp only [LinearMap.smul_apply,norm_smul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
      have hp : |b j|^us.length≤1 :=
        pow_le_one₀ (abs_nonneg _) (normalized_weight_le_one b hb j)
      have hpp : |b j|^(us.length+2)≤b j^2 := by
        rw [pow_add,sq_abs]
        simpa using mul_le_mul_of_nonneg_right hp (sq_nonneg (b j))
      have hh := mul_le_mul hpp (iterState_norm us) (norm_nonneg _) (sq_nonneg (b j))
      calc
        _ ≤ (b j^2*2^us.length)*‖x‖ :=
          mul_le_mul hh (gpOp_contraction a h j _ x) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    _ = _ := by rw [← Finset.sum_mul,hb,one_mul]

#print axioms gp_iter_bound
end
end YangEvenCuts
