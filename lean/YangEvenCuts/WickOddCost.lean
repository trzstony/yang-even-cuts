import YangEvenCuts.WickOddFirst

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

def wickSingletonEquiv (d:ℕ) : WickLabel d ≃ DetIndex (d+d) 1 where
  toFun t:=⟨{t},by simp⟩
  invFun I:=I.val.min' (Finset.card_pos.mp (by rw [I.property]; decide))
  left_inv t:=by simp
  right_inv I:=by
    obtain ⟨t,ht⟩:=Finset.card_eq_one.mp I.property
    apply Subtype.ext
    simp [ht]

theorem wickAnn_sum_sq {a:ℕ} (v:Form (d+d) a) (ha:0<a) :
    (∑ t:WickLabel d,‖Reused.ann t (gradeEmbed v)‖^2)=(a:ℝ)*‖gradeEmbed v‖^2 := by
  let v':Form (d+d) (1+(a-1)):=regrade (by omega) v
  have hv:gradeEmbed v'=gradeEmbed v:=gradeEmbed_regrade _ _
  have he:(∑ t:WickLabel d,‖Reused.ann t (gradeEmbed v')‖^2)=
      ∑ I:DetIndex (d+d) 1,normSq (partialContract v' I):=by
    apply Fintype.sum_equiv (wickSingletonEquiv d)
    intro t
    have hh:=wickOrderedAnn_partialContract (wickSingletonEquiv d t) v'
    have hres:Reused.ann t (gradeEmbed v')=gradeEmbed (partialContract v' (wickSingletonEquiv d t)):=by
      simpa [wickSingletonEquiv,wickOrderedAnn] using hh
    rw [hres,gradeEmbed_norm]
  rw [contraction_list_identity,Nat.choose_one_right,←gradeEmbed_norm,hv,show 1+(a-1)=a by omega] at he
  exact he

noncomputable def wickOddOneCost (b:ℝ) (a k:ℕ) (v:Reused.Fk (WickLabel d)) : ℝ :=
  ∑ t:WickLabel d,wickLossCost (-1) b (a-1) k
    (wickSharp (Reused.ann t v)) (Reused.ann t v)

theorem wickOddOneCost_cap (b:ℝ) (hb:0≤b) (hb':b≤1) {a J k:ℕ}
    (v:Form (d+d) a) (ha:Odd a) (hJ:a≤2*J) :
    wickOddOneCost b a k (gradeEmbed v)≤(2*(J:ℝ))^(k+1)*‖gradeEmbed v‖^2 := by
  obtain ⟨j,hj⟩:=ha
  have hh:0<a:=by omega
  calc
    _ ≤ ∑ t:WickLabel d,(2*(J:ℝ))^k*‖Reused.ann t (gradeEmbed v)‖^2 := by
      unfold wickOddOneCost
      apply Finset.sum_le_sum
      intro t _
      obtain ⟨x,hx⟩:=wickAnn_grade_pred v hh t
      obtain ⟨y,hy⟩:=wickSharp_grade x
      rw [hx,hy]
      have he:=wickLossCost_cap (-1) (by norm_num) b hb hb' (J:=J) (h:=k) y x (by omega) (by omega)
      rw [←hy,wickSharp_norm] at he
      rw [←hy,pow_two,←mul_assoc]
      exact he
    _ = (2*(J:ℝ))^k*((a:ℝ)*‖gradeEmbed v‖^2) := by rw [←Finset.mul_sum,wickAnn_sum_sq v hh]
    _ ≤ _ := by
      calc
        _ ≤ (2*(J:ℝ))^k*((2*(J:ℝ))*‖gradeEmbed v‖^2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (by positivity)) (by positivity)
        _ = _ := by rw [pow_succ]; ring

theorem wick_hplus_le_four_pow (h:ℕ) : h+1≤(4:ℕ)^h := by
  induction h with
  | zero=>simp
  | succ h ih =>
    rw [pow_succ]
    have hp:0<(4:ℕ)^h:=by positivity
    omega

/-- Coefficient-norm cost of the actual odd error at total loss h≥2:
one combined single-pair inverse plus both higher-loss expansions. -/
noncomputable def wickOddErrorCost (b:ℝ) (a h:ℕ) (v w:Reused.Fk (WickLabel d)) : ℝ :=
  wickOddOneCost b a (h-1) v+
  (∑ l∈(Finset.range (h+1)).filter (fun l=>2≤l),wickDoubleCost b a l (h-l) w v)+
  (∑ l∈(Finset.range (h+1)).filter (fun l=>2≤l),wickDoubleCost b a l (h-l) v w)

theorem wickOddErrorCost_cap (b:ℝ) (hb:0≤b) (hb':b≤1) {a J h:ℕ}
    (v w:Form (d+d) a) (ha:Odd a) (hJ:a≤2*J) (hh:2≤h)
    (hw:gradeEmbed w=wickSharp (gradeEmbed v)) :
    wickOddErrorCost b a h (gradeEmbed v) (gradeEmbed w)≤
      2*(8*(J:ℝ))^h*‖gradeEmbed v‖^2 := by
  classical
  let S:Finset ℕ:=(Finset.range (h+1)).filter (fun l=>2≤l)
  have hcard:S.card≤h-1:=by
    have he:S=Finset.Icc 2 h:=by ext l; simp [S]; omega
    rw [he,Nat.card_Icc]
    omega
  have hn:‖gradeEmbed w‖=‖gradeEmbed v‖:=by rw [hw,wickSharp_norm]
  have h₁:=wickOddOneCost_cap b hb hb' v ha hJ (k:=h-1)
  rw [show h-1+1=h by omega] at h₁
  have h₂: (∑ l∈S,wickDoubleCost b a l (h-l) (gradeEmbed w) (gradeEmbed v))≤
      (S.card:ℝ)*((2*(J:ℝ))^h*‖gradeEmbed v‖^2) := by
    calc
      _ ≤ ∑ l∈S,(2*(J:ℝ))^h*‖gradeEmbed v‖^2 := by
        apply Finset.sum_le_sum
        intro l hl
        have hl':l≤h:=by have := (Finset.mem_filter.mp hl).1; simp at this; omega
        have ht:=wickDoubleCost_cap b hb hb' w v hJ hJ (l:=l) (k:=h-l)
        rw [show l+(h-l)=h by omega,hn,mul_assoc,←pow_two] at ht
        exact ht
      _ = _ := by simp
  have h₃: (∑ l∈S,wickDoubleCost b a l (h-l) (gradeEmbed v) (gradeEmbed w))≤
      (S.card:ℝ)*((2*(J:ℝ))^h*‖gradeEmbed v‖^2) := by
    calc
      _ ≤ ∑ l∈S,(2*(J:ℝ))^h*‖gradeEmbed v‖^2 := by
        apply Finset.sum_le_sum
        intro l hl
        have hl':l≤h:=by have := (Finset.mem_filter.mp hl).1; simp at this; omega
        have ht:=wickDoubleCost_cap b hb hb' v w hJ hJ (l:=l) (k:=h-l)
        rw [show l+(h-l)=h by omega,hn,mul_assoc,←pow_two] at ht
        exact ht
      _ = _ := by simp
  change _+ (∑ l∈S,_) + (∑ l∈S,_) ≤ _
  calc
    _ ≤ (1+2*(S.card:ℝ))*((2*(J:ℝ))^h*‖gradeEmbed v‖^2) := by
      calc
        _ ≤ _ := add_le_add (add_le_add h₁ h₂) h₃
        _ = _ := by ring
    _ ≤ (2*(4:ℝ)^h)*((2*(J:ℝ))^h*‖gradeEmbed v‖^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hp:=wick_hplus_le_four_pow h
      have hc':(S.card:ℝ)≤h:=by exact_mod_cast (show S.card≤h by omega)
      have hp':(h:ℝ)+1≤(4:ℝ)^h:=by exact_mod_cast hp
      linarith
    _ = _ := by rw [mul_assoc,←mul_assoc ((4:ℝ)^h),←mul_pow]; ring

end
end YangEvenCuts
