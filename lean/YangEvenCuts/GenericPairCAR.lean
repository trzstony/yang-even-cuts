import YangEvenCuts.BandWordBounds
import YangEvenCuts.FrameCAR

/-! CAR pair algebra in an arbitrary orthonormal frame. Proofs use
only the instantiated CAR and actual Hilbert adjoint; the norm
of the diagonal commutator follows from idempotence, not coordinates. -/
namespace YangEvenCuts
open scoped BigOperators

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (a : ι → EndOp E) (h : Reused.CAR a)
include h

theorem car_anti_neg (i j : ι) : a i * a j = -(a j * a i) :=
  eq_neg_of_add_eq_zero_left (h.anti i j)

theorem car_sq_zero (i : ι) : a i * a i = 0 := by
  have hh := h.anti i i
  have hh' : (2:ℂ) • (a i*a i) = 0 := by simpa [two_smul] using hh
  exact (smul_eq_zero.mp hh').resolve_left (by norm_num)

theorem car_mixed_neg (i j : ι) (hne : i ≠ j) :
    a i * star (a j) = -(star (a j) * a i) := by
  apply eq_neg_of_add_eq_zero_left
  simpa [hne] using h.car i j

theorem car_diag_triple (i : ι) : a i * star (a i) * a i = a i := by
  have hh : a i * star (a i) + star (a i) * a i = 1 := by simpa using h.car i i
  calc
    _ = (a i * star (a i) + star (a i)*a i)*a i - star (a i)*(a i*a i) := by noncomm_ring
    _ = _ := by rw [hh,car_sq_zero a h i]; simp

theorem car_ann_norms (i : ι) (x : E) :
    ‖a i x‖^2 + ‖(star (a i)) x‖^2 = ‖x‖^2 := by
  have hc : a i * star (a i) + star (a i)*a i = 1 := by simpa using h.car i i
  have h₁ : Inner.inner ℂ (a i x) (a i x) = Inner.inner ℂ x ((star (a i)*a i) x) := by
    rw [mul_apply_eq_comp,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
  have h₂ : Inner.inner ℂ ((star (a i)) x) ((star (a i)) x) =
      Inner.inner ℂ x ((a i*star (a i)) x) := by
    have hh := LinearMap.adjoint_inner_right (star (a i)) x ((star (a i)) x)
    simpa only [← LinearMap.star_eq_adjoint,star_star,mul_apply_eq_comp] using hh.symm
  have h₃ : Inner.inner ℂ (a i x) (a i x) + Inner.inner ℂ ((star (a i)) x) ((star (a i)) x) =
      Inner.inner ℂ x x := by
    rw [h₁,h₂,← inner_add_right,← LinearMap.add_apply,add_comm (star (a i)*a i),hc,one_apply_eq_self]
  have hh := congrArg Complex.re h₃
  have hre (v:E) : (Inner.inner ℂ v v).re = ‖v‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) v
  simpa only [Complex.add_re,hre] using hh

theorem car_ann_contraction (i : ι) (x:E) : ‖a i x‖≤‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  nlinarith [car_ann_norms a h i x,sq_nonneg ‖(star (a i)) x‖]

theorem car_cre_contraction (i : ι) (x:E) : ‖(star (a i)) x‖≤‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  nlinarith [car_ann_norms a h i x,sq_nonneg ‖a i x‖]

theorem car_pair_sq (i j : ι) : (a j*a i)*(a j*a i)=0 := by
  calc
    _ = a j*(a i*a j)*a i := by noncomm_ring
    _ = 0 := by rw [car_anti_neg a h i j]; simp [← mul_assoc,car_sq_zero a h j]

theorem car_pair_triple (i j : ι) (hne : i≠j) :
    (a j*a i)*star (a j*a i)*(a j*a i) = a j*a i := by
  have hb : (a i*star (a i)) * a j = a j*(a i*star (a i)) := by
    have hji := car_mixed_neg a h j i hne.symm
    have hij := car_anti_neg a h i j
    calc
      _ = -(a i*(a j*star (a i))) := by rw [hji]; noncomm_ring
      _ = _ := by rw [← mul_assoc,hij]; noncomm_ring
  have hc : (a i*star (a i)) * star (a j) = star (a j)*(a i*star (a i)) := by
    have hh := congrArg star hb
    simp only [star_mul,star_star] at hh
    exact hh.symm
  rw [star_mul]
  calc
    _ = a j*((a i*star (a i))*star (a j))*a j*a i := by noncomm_ring
    _ = a j*star (a j)*((a i*star (a i))*a j)*a i := by rw [hc]; noncomm_ring
    _ = (a j*star (a j)*a j)*(a i*star (a i)*a i) := by rw [hb]; noncomm_ring
    _ = _ := by rw [car_diag_triple a h,car_diag_triple a h]

omit h in
theorem selfadjoint_tripoten_contraction (J : EndOp E) (hs : star J = J)
    (h3 : J*J*J=J) (x:E) : ‖J x‖≤‖x‖ := by
  have h4 : (J*J)*(J*J)=J*J := by
    calc
      _ = (J*J*J)*J := by noncomm_ring
      _ = _ := by rw [h3]
  have hre (v:E) : (Inner.inner ℂ v v).re = ‖v‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) v
  have hadj (y z : E) : Inner.inner ℂ (J y) z = Inner.inner ℂ y (J z) := by
    have hAdj : J.adjoint = J := by simpa only [← LinearMap.star_eq_adjoint] using hs
    calc
      _ = Inner.inner ℂ (J.adjoint y) z := by rw [hAdj]
      _ = _ := LinearMap.adjoint_inner_left J z y
  have hself : ‖J x‖^2 = (Inner.inner ℂ x ((J*J) x)).re := by
    rw [mul_apply_eq_comp,← hadj,hre]
  have hnorm : ‖(J*J) x‖^2 = ‖J x‖^2 := by
    rw [hself,← hre]
    have he : Inner.inner ℂ ((J*J) x) ((J*J) x) = Inner.inner ℂ x (((J*J)*(J*J)) x) := by
      simp only [mul_apply_eq_comp,hadj]
    rw [he,h4]
  have hnorm' : ‖(J*J) x‖ = ‖J x‖ := by
    exact le_antisymm (le_of_sq_le_sq hnorm.le (norm_nonneg _)) (le_of_sq_le_sq hnorm.ge (norm_nonneg _))
  have h := (Complex.re_le_norm (Inner.inner ℂ x ((J*J) x))).trans
    (norm_inner_le_norm (𝕜:=ℂ) x ((J*J) x))
  rw [← hself,hnorm'] at h
  by_cases hz : ‖J x‖=0
  · simpa [hz] using norm_nonneg x
  · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    simpa [pow_two,mul_comm] using h

theorem car_pairJ_contraction (i j : ι) (hne : i≠j) (x:E) :
    ‖opComm (a j*a i) (star (a j*a i)) x‖≤‖x‖ := by
  let P := a j*a i
  have hP : P*P=0 := car_pair_sq a h i j
  have hP' : star P*star P=0 := by simpa only [star_mul,star_zero] using congrArg star hP
  have ht : P*star P*P=P := car_pair_triple a h i j hne
  have ht' : star P*P*star P=star P := by
    have hh := congrArg star ht
    simpa only [star_mul,star_star,mul_assoc] using hh
  let J := opComm P (star P)
  apply selfadjoint_tripoten_contraction
  · simp [opComm,star_sub,star_mul]
  · unfold opComm
    have h1 : (P*star P)*(P*star P)=P*star P := by rw [← mul_assoc,ht]
    have h2 : (star P*P)*(star P*P)=star P*P := by rw [← mul_assoc,ht']
    have h3 : (P*star P)*(star P*P)=0 := by rw [show (P*star P)*(star P*P)=P*(star P*star P)*P by noncomm_ring,hP']; simp
    have h4 : (star P*P)*(P*star P)=0 := by rw [show (star P*P)*(P*star P)=star P*(P*P)*star P by noncomm_ring,hP]; simp
    rw [show (P*star P-star P*P)*(P*star P-star P*P) =
      (P*star P)*(P*star P) - (P*star P)*(star P*P) - (star P*P)*(P*star P) + (star P*P)*(star P*P) by noncomm_ring,
      h1,h2,h3,h4]
    rw [sub_zero,sub_zero]
    change (P*star P+star P*P)*(P*star P-star P*P)=P*star P-star P*P
    rw [show (P*star P+star P*P)*(P*star P-star P*P) =
      (P*star P)*(P*star P) - (P*star P)*(star P*P) + (star P*P)*(P*star P) - (star P*P)*(star P*P) by noncomm_ring,
      h1,h2,h3,h4]
    simp

#print axioms car_pair_triple
#print axioms car_pairJ_contraction
end
end YangEvenCuts
