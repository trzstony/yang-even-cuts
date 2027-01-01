import YangEvenCuts.IteratedPairComm

/-! All iterated letter commutators in the canonical pair frame,
with the exact dimension-independent 2^h bound of §4. -/
namespace YangEvenCuts
open scoped BigOperators

inductive PlaneKind where
  | lower | upper | diag
  deriving DecidableEq

noncomputable def planeOp {n : ℕ} (j : Fin n) : PlaneKind → FockOp n
  | .lower => lowerPlane j
  | .upper => star (lowerPlane j)
  | .diag => planeJ j

noncomputable def planeLetter {n : ℕ} (j : Fin n) (u : Bool) : FockOp n :=
  planeOp j (if u then .upper else .lower)

def bracketStep (u : Bool) (p : PlaneKind) : ℂ × PlaneKind :=
  match u,p with
  | false,.lower => (0,.diag)
  | false,.upper => (1,.diag)
  | false,.diag => (-2,.lower)
  | true,.lower => (-1,.diag)
  | true,.upper => (0,.diag)
  | true,.diag => (2,.upper)

theorem bracketStep_norm (u : Bool) (p : PlaneKind) : ‖(bracketStep u p).1‖ ≤ 2 := by
  cases u <;> cases p <;> norm_num [bracketStep]

theorem plane_same_bracket {n : ℕ} (j : Fin n) (u : Bool) (p : PlaneKind) :
    opComm (planeLetter j u) (planeOp j p) =
      (bracketStep u p).1 • planeOp j (bracketStep u p).2 := by
  cases u <;> cases p <;>
    simp [planeLetter,planeOp,bracketStep,lower_J_same,upper_J_same]
  all_goals simp [planeJ,opComm] <;> noncomm_ring

theorem plane_cross_bracket {n : ℕ} (i j : Fin n) (h : i ≠ j) (u : Bool) (p : PlaneKind) :
    opComm (planeLetter i u) (planeOp j p) = 0 := by
  cases u <;> cases p <;> simp only [planeLetter,planeOp,Bool.false_eq_true,if_false,if_true]
  · unfold opComm; rw [lowerPlanes_commute i j,sub_self]
  · unfold opComm; rw [crossPlane_commute i j h,sub_self]
  · exact lower_J_cross i j h
  · unfold opComm; rw [crossPlane_commute j i h.symm,sub_self]
  · unfold opComm; rw [upperPlanes_commute i j,sub_self]
  · exact upper_J_cross i j h

theorem planeOp_contraction {n : ℕ} (j : Fin n) (p : PlaneKind) (f : PlaneFock n) :
    ‖planeOp j p f‖ ≤ ‖f‖ := by
  cases p
  · exact lowerPlane_contraction j f
  · exact upperPlane_contraction j f
  · exact planeJ_contraction j f

noncomputable def weightedLetter {n : ℕ} (b : Fin n → ℝ) (u : Bool) : FockOp n :=
  ∑ j, (b j : ℂ) • planeLetter j u

theorem weightedLetter_eq {n : ℕ} (b : Fin n → ℝ) (u : Bool) :
    weightedLetter b u = if u then star (weightedLower b) else weightedLower b := by
  cases u <;> simp [weightedLetter,planeLetter,planeOp,weightedLower,weightedLower_star]

-- The multivariate scalar expression for the commutator reduces to its
-- diagonal because every distinct-plane bracket vanishes.
theorem weighted_bracket {n : ℕ} (b : Fin n → ℝ) (c : Fin n → ℂ)
    (u : Bool) (p : PlaneKind) :
    opComm (weightedLetter b u) (∑ j, c j • planeOp j p) =
      ∑ j, ((b j : ℂ) * c j * (bracketStep u p).1) •
        planeOp j (bracketStep u p).2 := by
  classical
  unfold weightedLetter opComm
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [show (∑ j : Fin n, ∑ i : Fin n, ((b i : ℂ) • planeLetter i u) * (c j • planeOp j p)) =
      ∑ i : Fin n, ∑ j : Fin n, ((b i : ℂ) • planeLetter i u) * (c j • planeOp j p) from Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp only [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm (c i) (b i : ℂ),← smul_sub]
    change ((b i : ℂ) * c i) • opComm (planeLetter i u) (planeOp i p) = _
    rw [plane_same_bracket,smul_smul]
  · intro j _ hj
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm (c j) (b i : ℂ),← smul_sub]
    change ((b i : ℂ) * c j) • opComm (planeLetter i u) (planeOp j p) = 0
    rw [plane_cross_bracket i j hj.symm,smul_zero]
  · simp

def iterState : List Bool → ℂ × PlaneKind
  | [] => (1,.diag)
  | u::us => let p := iterState us
             (p.1 * (bracketStep u p.2).1,(bracketStep u p.2).2)

theorem iterState_norm (us : List Bool) : ‖(iterState us).1‖ ≤ 2^us.length := by
  induction us with
  | nil => norm_num [iterState]
  | cons u us ih =>
    simp only [iterState,List.length_cons,norm_mul,pow_succ]
    exact mul_le_mul ih (bracketStep_norm u (iterState us).2) (norm_nonneg _) (by positivity)

noncomputable def iteratedPairComm {n : ℕ} (b : Fin n → ℝ) : List Bool → FockOp n
  | [] => opComm (weightedLower b) (star (weightedLower b))
  | u::us => opComm (weightedLetter b u) (iteratedPairComm b us)

theorem iteratedPairComm_formula {n : ℕ} (b : Fin n → ℝ) (us : List Bool) :
    iteratedPairComm b us =
      ∑ j, ((b j : ℂ)^(us.length+2) * (iterState us).1) • planeOp j (iterState us).2 := by
  induction us with
  | nil =>
    simp only [iteratedPairComm,iterState,List.length_nil,zero_add,mul_one,planeOp,planeJ,opComm]
    exact weighted_commutator b
  | cons u us ih =>
    rw [iteratedPairComm,ih,weighted_bracket]
    simp only [iterState,List.length_cons]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [show us.length + 1 + 2 = us.length + 2 + 1 by omega,pow_succ]
    ring

theorem normalized_weight_le_one {n : ℕ} (b : Fin n → ℝ) (hb : ∑ j, b j^2 = 1)
    (j : Fin n) : |b j| ≤ 1 := by
  have h := Finset.single_le_sum (f := fun j => b j^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  rw [hb] at h
  exact abs_le.mpr (by constructor <;> nlinarith)

theorem iteratedPairComm_bound {n : ℕ} (b : Fin n → ℝ) (hb : ∑ j, b j^2 = 1)
    (us : List Bool) (f : PlaneFock n) :
    ‖iteratedPairComm b us f‖ ≤ 2^us.length * ‖f‖ := by
  rw [iteratedPairComm_formula,LinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, (b j)^2 * (2^us.length * ‖f‖) := by
      apply Finset.sum_le_sum
      intro j _
      simp only [LinearMap.smul_apply,norm_smul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
      have hp : |b j|^us.length ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (normalized_weight_le_one b hb j)
      have hpp : |b j|^(us.length+2) ≤ b j^2 := by
        rw [pow_add,sq_abs]
        simpa using mul_le_mul_of_nonneg_right hp (sq_nonneg (b j))
      have h := mul_le_mul hpp (iterState_norm us) (norm_nonneg _) (sq_nonneg (b j))
      calc
        _ ≤ (b j^2 * 2^us.length) * ‖f‖ :=
          mul_le_mul h (planeOp_contraction j _ f) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    _ = _ := by rw [← Finset.sum_mul,hb,one_mul]

#print axioms iteratedPairComm_formula
#print axioms iteratedPairComm_bound
end YangEvenCuts
