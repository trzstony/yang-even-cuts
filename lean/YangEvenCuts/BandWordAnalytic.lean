import YangEvenCuts.BandWordBounds
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! §4: the uniform ordered word bound on any invariant spectral band.
Only the exact quadratic upper bound of N+1 on that band is needed. -/
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

theorem binomial_word_cost (b : ℝ) (s : ℕ) (hb : 0 < b) (hs : 4*(s:ℝ) ≤ b) :
    (b+2)^s ≤ 2*b^s := by
  have hstrong (t : ℕ) (ht : t ≤ s) : (b-2*(t:ℝ)) * (b+2)^t ≤ b^(t+1) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hi := ih (by omega)
      rw [pow_succ,show t+1+1=t+1+1 by rfl,pow_succ b]
      push_cast
      have hprod : (b-2*((t:ℝ)+1))*(b+2) ≤ b*(b-2*(t:ℝ)) := by nlinarith
      have hh := mul_le_mul_of_nonneg_right hprod (show 0≤(b+2)^t by positivity)
      have hhi := mul_le_mul_of_nonneg_left hi hb.le
      nlinarith only [hh,hhi]
  have h := hstrong s le_rfl
  have hhalf : b/2 ≤ b-2*(s:ℝ) := by linarith
  have hh := mul_le_mul_of_nonneg_right hhalf (show 0≤(b+2)^s by positivity)
  rw [pow_succ] at h
  apply le_of_mul_le_mul_left _ hb
  nlinarith [h,hh]

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "⟪" x ", " y "⟫" => Inner.inner ℂ x y

theorem alLetter_quadratic (A : EndOp E) (hJ : ∀ y : E, ‖alJ A y‖ ≤ ‖y‖)
    (u : Bool) (y : E) :
    ‖alLetter A u y‖^2 ≤ (⟪y, (alN A+1) y⟫).re := by
  have h₁ : (⟪y, alN A y⟫).re = ‖A y‖^2 := by
    rw [alN,mul_apply_eq_comp,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜:=ℂ) _
  have h₂ : (⟪y, (A*star A) y⟫).re = ‖(star A) y‖^2 := by
    have h := LinearMap.adjoint_inner_right (star A) y ((star A) y)
    have hh : ⟪y,(A*star A) y⟫ = ⟪(star A) y,(star A) y⟫ := by
      simpa only [← LinearMap.star_eq_adjoint,star_star,mul_apply_eq_comp] using h
    rw [hh]
    exact inner_self_eq_norm_sq (𝕜:=ℂ) _
  have h₃ : (⟪y,alJ A y⟫).re ≤ ‖y‖^2 := by
    have h := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜:=ℂ) y (alJ A y))
    exact h.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_left (hJ y) (norm_nonneg _))
  have h₄ : (⟪y,(alN A+1) y⟫).re = ‖A y‖^2+‖y‖^2 := by
    rw [LinearMap.add_apply,inner_add_right,Complex.add_re,h₁,one_apply_eq_self]
    rw [show (⟪y,y⟫).re = ‖y‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _]
  have h₅ : (⟪y,alJ A y⟫).re = ‖(star A) y‖^2-‖A y‖^2 := by
    unfold alJ opComm
    rw [LinearMap.sub_apply,inner_sub_right,Complex.sub_re,h₂]
    exact congrArg (fun a : ℝ => ‖(star A) y‖^2-a) h₁
  rw [h₄]
  cases u <;> simp only [alLetter,Bool.false_eq_true,ite_false,ite_true]
  · nlinarith [sq_nonneg ‖y‖]
  · linarith

/-- For an invariant subspace on which N+1 has norm ≤(j+1)^2, every
s-letter word obeys exactly (j+1+4s)^s on that subspace. -/
theorem band_word_bound (A : EndOp E) (P : Submodule ℂ E) (j : ℝ) (hj : 1≤j)
    (hIter : ∀ v : List Bool, ∀ y : E, ‖alIter A v y‖ ≤ 2^v.length * ‖y‖)
    (hInv : ∀ x∈P, (alN A+1) x ∈ P)
    (hBand : ∀ x∈P, ‖(alN A+1) x‖ ≤ (j+1)^2 * ‖x‖)
    (s : ℕ) :
    ∀ w : List Bool, w.length≤s → ∀ x∈P,
      ‖alWord A w x‖ ≤ (j+1+4*(s:ℝ))^w.length*‖x‖ := by
  have hJ : ∀ y : E, ‖alJ A y‖ ≤ ‖y‖ := by
    intro y
    simpa [alIter] using hIter [] y
  induction s with
  | zero =>
    intro w hw x hx
    have hw' : w=[] := List.length_eq_zero_iff.mp (by omega)
    subst w
    simp [alWord]
  | succ s ih =>
    intro w hw x hx
    let b : ℝ := j+1+4*(s:ℝ)
    have hb : 0 < b := by dsimp [b]; linarith
    have hs : 4*(s:ℝ) ≤ b := by dsimp [b]; linarith
    let B : ℝ := j+1+4*((s+1:ℕ):ℝ)
    have hBB : B=b+4 := by dsimp [B,b]; push_cast; ring
    have hbB : b ≤ B := by linarith
    by_cases hshort : w.length≤s
    · exact (ih w hshort x hx).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hbB _) (norm_nonneg _))
    have hl : w.length=s+1 := by omega
    cases w with
    | nil => simp at hl
    | cons u v =>
      have hv : v.length=s := by simp at hl; omega
      have hword : ∀ z : List Bool, z.length≤s → ‖alWord A z x‖ ≤ b^z.length*‖x‖ :=
        fun z hz => ih z hz x hx
      have hvx : ‖alWord A v x‖ ≤ b^s*‖x‖ := by simpa [hv] using hword v (by omega)
      have hc := word_comm_cost A x b s hb.le hIter hword [] v (by simp [hv])
      have hc' : ‖opComm (alN A) (alWord A v) x‖ ≤ 2*(s:ℝ)*b^s*‖x‖ := by
        simp only [alWord,List.length_nil,one_mul,zero_add,hv] at hc
        have hpow := binomial_word_cost b s hb hs
        have hh := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (show (0:ℝ)≤s by positivity)) (norm_nonneg x)
        exact hc.trans (by nlinarith only [hh])
      have hcomm :
        (alN A+1) * alWord A v =
          alWord A v * (alN A+1) + opComm (alN A) (alWord A v) := by
        unfold opComm
        noncomm_ring
      have hNV : ‖(alN A+1) (alWord A v x)‖ ≤
        ((j+1)^2+2*(s:ℝ))*b^s*‖x‖ := by
        change ‖((alN A+1)*alWord A v) x‖ ≤ _
        rw [hcomm,LinearMap.add_apply,mul_apply_eq_comp]
        have hV := ih v (by omega) ((alN A+1) x) (hInv x hx)
        rw [hv] at hV
        have hV' : ‖alWord A v ((alN A+1) x)‖ ≤ b^s*((j+1)^2*‖x‖) :=
          hV.trans (mul_le_mul_of_nonneg_left (hBand x hx) (by positivity : 0≤b^s))
        refine (norm_add_le _ _).trans ?_
        calc
          _ ≤ b^s*((j+1)^2*‖x‖) + 2*(s:ℝ)*b^s*‖x‖ := add_le_add hV' hc'
          _ = _ := by ring
      have h := alLetter_quadratic A hJ u (alWord A v x)
      have hinner := (Complex.re_le_norm _).trans
        (norm_inner_le_norm (𝕜:=ℂ) (alWord A v x) ((alN A+1) (alWord A v x)))
      have hsq : ‖alLetter A u (alWord A v x)‖^2 ≤ ((j+1)^2+2*(s:ℝ))*(b^s*‖x‖)^2 := by
        refine h.trans (hinner.trans ?_)
        calc
          _ ≤ (b^s*‖x‖)*(((j+1)^2+2*(s:ℝ))*b^s*‖x‖) :=
            mul_le_mul hvx hNV (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hBsq : (j+1)^2+2*(s:ℝ) ≤ B^2 := by
        rw [hBB]; dsimp [b]; nlinarith [show (0:ℝ)≤s by positivity]
      have hcomp : ((j+1)^2+2*(s:ℝ))*(b^s*‖x‖)^2 ≤ (B^(s+1)*‖x‖)^2 := by
        calc
          _ ≤ B^2*(b^s*‖x‖)^2 := mul_le_mul_of_nonneg_right hBsq (sq_nonneg _)
          _ ≤ B^2*(B^s*‖x‖)^2 := by
            have hp := pow_le_pow_left₀ hb.le hbB s
            have hh := mul_le_mul_of_nonneg_right hp (norm_nonneg x)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2) (sq_nonneg _)
          _ = _ := by rw [pow_succ]; ring
      change ‖alLetter A u (alWord A v x)‖ ≤ B^(v.length+1)*‖x‖
      rw [hv]
      exact le_of_sq_le_sq (hsq.trans hcomp) (by positivity)

#print axioms band_word_bound
end
end YangEvenCuts
