import YangEvenCuts.SkewNorm

/-! The singular weights of a unit exterior two-form have squared sum
one in the orthonormal paired frame, with all normalization factors proved. -/
namespace YangEvenCuts
open scoped BigOperators

noncomputable def frameTensor {d : ℕ} (e : Frame d) (a b : Fin d) (i j : Fin d) : ℂ :=
  e.vec a (singletonIndex i) * e.vec b (singletonIndex j)

def matrixInner {d : ℕ} (A B : Fin d → Fin d → ℂ) : ℂ :=
  ∑ i, ∑ j, star (A i j) * B i j

theorem frameCoord_inner {d : ℕ} (e : Frame d) (a b : Fin d) :
    (∑ i, star (e.vec a (singletonIndex i)) * e.vec b (singletonIndex i)) =
      if a=b then 1 else 0 := by
  have h := e.orthonormal a b
  unfold inner at h
  rw [← (singletonEquiv d).sum_comp] at h
  exact h

theorem frameTensor_inner {d : ℕ} (e : Frame d) (a b c f : Fin d) :
    matrixInner (frameTensor e a b) (frameTensor e c f) =
      (if a=c then 1 else 0) * (if b=f then 1 else 0) := by
  unfold matrixInner frameTensor
  simp only [star_mul]
  rw [← frameCoord_inner e a c,← frameCoord_inner e b f,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

noncomputable def planeTensor {n : ℕ} (e : Frame (2*n)) (p : Fin n) (i j : Fin (2*n)) : ℂ :=
  frameTensor e (evenCoord p) (oddCoord p) i j -
    frameTensor e (oddCoord p) (evenCoord p) i j

theorem planeTensor_inner {n : ℕ} (e : Frame (2*n)) (p q : Fin n) :
    matrixInner (planeTensor e p) (planeTensor e q) = if p=q then 2 else 0 := by
  have he := evenCoord_injective n
  have ho := oddCoord_injective n
  have hx := even_ne_odd p q
  have hy := even_ne_odd q p
  unfold planeTensor
  have h : matrixInner
      (fun i j => frameTensor e (evenCoord p) (oddCoord p) i j -
        frameTensor e (oddCoord p) (evenCoord p) i j)
      (fun i j => frameTensor e (evenCoord q) (oddCoord q) i j -
        frameTensor e (oddCoord q) (evenCoord q) i j) =
      matrixInner (frameTensor e (evenCoord p) (oddCoord p)) (frameTensor e (evenCoord q) (oddCoord q)) -
      matrixInner (frameTensor e (evenCoord p) (oddCoord p)) (frameTensor e (oddCoord q) (evenCoord q)) -
      matrixInner (frameTensor e (oddCoord p) (evenCoord p)) (frameTensor e (evenCoord q) (oddCoord q)) +
      matrixInner (frameTensor e (oddCoord p) (evenCoord p)) (frameTensor e (oddCoord q) (evenCoord q)) := by
    unfold matrixInner
    simp only [star_sub,sub_mul,mul_sub,Finset.sum_sub_distrib]
    abel
  rw [h,frameTensor_inner,frameTensor_inner,frameTensor_inner,frameTensor_inner]
  by_cases hp : p=q
  · subst q; norm_num [hx,hy]
  · simp [hp,hx,hy,show evenCoord p ≠ evenCoord q from fun h => hp (he h),
      show oddCoord p ≠ oddCoord q from fun h => hp (ho h)]

theorem matrixInner_sum_weight {d : ℕ} {ι : Type*} [Fintype ι]
    (f g : ι → Fin d → Fin d → ℂ) (c e : ι → ℂ) :
    matrixInner (fun i j => ∑ a, c a * f a i j) (fun i j => ∑ a, e a * g a i j) =
      ∑ a, ∑ b, star (c a)*e b*matrixInner (f a) (g b) := by
  unfold matrixInner
  simp only [star_sum,Finset.sum_mul, Finset.mul_sum,star_mul]
  -- Reindex the finite sums explicitly.
  calc
    (∑ i, ∑ j, ∑ b, ∑ a, (star (f a i j) * star (c a)) * (e b * g b i j)) =
      ∑ i, ∑ b, ∑ j, ∑ a, (star (f a i j) * star (c a)) * (e b * g b i j) := by
        apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
    _ = ∑ b, ∑ i, ∑ j, ∑ a, (star (f a i j) * star (c a)) * (e b * g b i j) := Finset.sum_comm
    _ = ∑ b, ∑ i, ∑ a, ∑ j, (star (f a i j) * star (c a)) * (e b * g b i j) := by
        apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ i, ∑ j, (star (f a i j) * star (c a)) * (e b * g b i j) := by
        apply Finset.sum_congr rfl; intro b _; exact Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ i, ∑ j, (star (f a i j) * star (c a)) * (e b * g b i j) := Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        ring

theorem planeTensor_weighted_inner {n : ℕ} (e : Frame (2*n)) (b : Fin n → ℝ) :
    matrixInner (fun i j => ∑ p, (b p : ℂ)*planeTensor e p i j)
      (fun i j => ∑ p, (b p : ℂ)*planeTensor e p i j) =
      (2:ℂ) * ((∑ p, (b p)^2 : ℝ) : ℂ) := by
  rw [matrixInner_sum_weight]
  simp only [planeTensor_inner,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single p]
  · push_cast; simp; ring
  · intro q _ h; simp [Ne.symm h]
  · simp

theorem twoForm_unit_frame (n : ℕ) (w : Form (2*n) 2) (hw : IsUnit w) :
    ∃ (e : Frame (2*n)) (b : Fin n → ℝ), (∀ p, 0 ≤ b p) ∧ (∑ p, b p^2 = 1) ∧
    ∀ I, w I = ∑ p : Fin n, (b p : ℂ) *
      wedge (e.vec (evenCoord p)) (e.vec (oddCoord p)) I := by
  obtain ⟨e,b,hb,he⟩ := twoForm_frame n w
  refine ⟨e,b,hb,?_,he⟩
  have hsk : skewOfForm w = fun i j => ∑ p, (b p : ℂ)*planeTensor e p i j := by
    rw [show w = fun I => ∑ p : Fin n, (b p : ℂ)*wedge (e.vec (evenCoord p)) (e.vec (oddCoord p)) I from funext he,
      skewOfForm_sum]
    ext i j
    simp [Matrix.sum_apply,skewOfForm_smul,Matrix.smul_apply,skewOfForm_wedge_one_one,planeTensor,frameTensor]
    apply Finset.sum_congr rfl; intro p _; ring
  have hh : (matrixInner (skewOfForm w) (skewOfForm w)).re = 2 * normSq w := by
    unfold matrixInner
    simp only [Complex.re_sum,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
    exact skewNormSq w
  rw [hsk,planeTensor_weighted_inner] at hh
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,show normSq w=1 from hw,mul_one] at hh
  norm_num at hh
  linarith

#print axioms twoForm_unit_frame
#print axioms planeTensor_inner
#print axioms planeTensor_weighted_inner
end YangEvenCuts
