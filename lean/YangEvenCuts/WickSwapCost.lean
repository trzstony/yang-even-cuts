import YangEvenCuts.WickDropRatios

namespace YangEvenCuts
open scoped BigOperators

noncomputable def wickSwapTerm (B:ℝ) (J a c h:ℕ) : ℝ :=
  (8*(J:ℝ))^h*wickDrop B J a h*wickDrop B J c h

theorem wickSwapTerm_nonneg {B:ℝ} (hB:0<B) {J:ℕ} (hJ:1≤J) (a c h:ℕ) :
    0≤wickSwapTerm B J a c h:=by
  unfold wickSwapTerm
  exact mul_nonneg (mul_nonneg (by positivity) (wickDrop_nonneg hB hJ a h)) (wickDrop_nonneg hB hJ c h)

theorem wickSwapTerm_one {B:ℝ} (hB:0<B) {J a c:ℕ} (hJ:1≤J)
    (ha:0<a) (hc:0<c) (haJ:a≤2*J) (hcJ:c≤2*J) (he:Even a) :
    wickSwapTerm B J a c 1≤max (72*(J:ℝ)^4/B) (8*(J:ℝ)*Real.sqrt ((J:ℝ)/B)) := by
  have hA:=wickDrop_one_even hB hJ ha haJ he
  have hS:0≤(J:ℝ)/B:=by positivity
  have hJ0:0<(J:ℝ):=by exact_mod_cast (show 0<J by omega)
  rcases Nat.even_or_odd c with hce|hco
  · have hC:=wickDrop_one_even hB hJ hc hcJ hce
    unfold wickSwapTerm
    rw [pow_one]
    calc
      _ ≤ 8*(J:ℝ)*(3*(J:ℝ)*Real.sqrt ((J:ℝ)/B))*(3*(J:ℝ)*Real.sqrt ((J:ℝ)/B)):=by
        gcongr <;> apply wickDrop_nonneg hB hJ
      _ = 72*(J:ℝ)^4/B:=by
        have hh:=Real.sq_sqrt hS
        calc
          _ = 72*(J:ℝ)^3*(Real.sqrt ((J:ℝ)/B))^2:=by ring
          _ = _:=by rw [hh]; ring
      _ ≤ _:=le_max_left _ _
  · rw [wickSwapTerm,pow_one,wickDrop_one_odd hB hJ hco]
    calc
      _ ≤ 8*(J:ℝ)*(3*(J:ℝ)*Real.sqrt ((J:ℝ)/B))*(1/(3*(J:ℝ))):=by gcongr
      _ = 8*(J:ℝ)*Real.sqrt ((J:ℝ)/B):=by field_simp
      _ ≤ _:=le_max_right _ _

theorem wickSwapTerm_two {B:ℝ} (hB:0<B) {J a c:ℕ} (hJ:1≤J)
    (ha:2≤a) (hc:2≤c) (haJ:a≤2*J) (hcJ:c≤2*J) :
    wickSwapTerm B J a c 2≤64*(J:ℝ)^3/B := by
  have hA:=wickDrop_two_bound hB hJ ha haJ
  have hC:=wickDrop_two_bound hB hJ hc hcJ
  unfold wickSwapTerm
  calc
    _ ≤ (8*(J:ℝ))^2*Real.sqrt ((J:ℝ)/B)*Real.sqrt ((J:ℝ)/B):=by
      gcongr <;> apply wickDrop_nonneg hB hJ
    _ = 64*(J:ℝ)^3/B:=by
      calc
        _ = 64*(J:ℝ)^2*(Real.sqrt ((J:ℝ)/B))^2:=by ring
        _ = _:=by rw [Real.sq_sqrt (by positivity)]; ring

theorem wickSwapTerm_step {B:ℝ} (hB:0<B) {J a c h:ℕ} (hJ:1≤J)
    (ha:h+2≤a) (hc:h+2≤c) (haJ:a≤2*J) (hcJ:c≤2*J) :
    wickSwapTerm B J a c (h+2)≤(64*(J:ℝ)^3/B)*wickSwapTerm B J a c h := by
  have hB' :=wickSwapTerm_two hB hJ (a:=a-h) (c:=c-h) (by omega) (by omega) (by omega) (by omega)
  have he:wickSwapTerm B J a c (h+2)=wickSwapTerm B J (a-h) (c-h) 2*wickSwapTerm B J a c h:=by
    unfold wickSwapTerm
    rw [pow_add,wickDrop_add hB hJ,wickDrop_add hB hJ]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right hB' (wickSwapTerm_nonneg hB hJ a c h)

theorem wickSwapTerm_uniform {B:ℝ} (hB:0<B) {J a c:ℕ} (hJ:1≤J)
    (haJ:a≤2*J) (hcJ:c≤2*J) (he:Even a)
    (hr:64*(J:ℝ)^3/B≤1) (M:ℝ)
    (hM₁:72*(J:ℝ)^4/B≤M) (hM₂:8*(J:ℝ)*Real.sqrt ((J:ℝ)/B)≤M)
    (hM₃:64*(J:ℝ)^3/B≤M) :
    ∀ h:ℕ,1≤h→h≤a→h≤c→wickSwapTerm B J a c h≤M := by
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro hh ha hc
    by_cases h1:h=1
    · subst h
      exact (wickSwapTerm_one hB hJ (by omega) (by omega) haJ hcJ he).trans (max_le hM₁ hM₂)
    · by_cases h2:h=2
      · subst h
        exact (wickSwapTerm_two hB hJ (by omega) (by omega) haJ hcJ).trans hM₃
      · have hp:wickSwapTerm B J a c (h-2)≤M:=ih (h-2) (by omega) (by omega) (by omega) (by omega)
        have hs:=wickSwapTerm_step hB hJ (a:=a) (c:=c) (h:=h-2) (by omega) (by omega) haJ hcJ
        rw [show h-2+2=h by omega] at hs
        exact hs.trans ((mul_le_of_le_one_left (wickSwapTerm_nonneg hB hJ _ _ _) hr).trans hp)

end YangEvenCuts
