import YangEvenCuts.WickFock
import Mathlib.Data.Nat.Choose.Bounds

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

def wickPartnerEquiv (d:ℕ) : WickLabel d ≃ WickLabel d where
  toFun := wickPartner d
  invFun := wickPartner d
  left_inv := wickPartner_involutive
  right_inv := wickPartner_involutive

def wickPartnerDet (d h:ℕ) : DetIndex (d+d) h ≃ DetIndex (d+d) h where
  toFun I := ⟨I.val.map (wickPartnerEquiv d).toEmbedding,by simpa using I.property⟩
  invFun I := ⟨I.val.map (wickPartnerEquiv d).toEmbedding,by simpa using I.property⟩
  left_inv I := by
    apply Subtype.ext
    simp only [Finset.map_map]
    have he:((wickPartnerEquiv d).toEmbedding.trans (wickPartnerEquiv d).toEmbedding)=Function.Embedding.refl _:=by
      apply Function.Embedding.ext; intro x; exact wickPartner_involutive x
    rw [he,Finset.map_refl]
  right_inv I := by
    apply Subtype.ext
    simp only [Finset.map_map]
    have he:((wickPartnerEquiv d).toEmbedding.trans (wickPartnerEquiv d).toEmbedding)=Function.Embedding.refl _:=by
      apply Function.Embedding.ext; intro x; exact wickPartner_involutive x
    rw [he,Finset.map_refl]

theorem wickD_partner_norm (b:ℝ) (hb:0≤b) (hb':b≤1) (a:WickLabel d) :
    ‖wickD b a (wickPartner d a)‖≤1 := by
  refine Fin.addCases ?_ ?_ a <;> intro i
  · rw [wickPartner_left,wickD_LR,if_pos rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb]
    exact hb'
  · rw [wickPartner_right,wickD_RL,if_pos rfl,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    linarith

theorem wickWeight_norm (b:ℝ) (hb:0≤b) (hb':b≤1) (I:Finset (WickLabel d)) :
    ‖∏ t∈I,wickD b t (wickPartner d t)‖≤1 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert t I ht ih =>
    rw [Finset.prod_insert ht,norm_mul]
    simpa using mul_le_mul (wickD_partner_norm b hb hb' t) ih (norm_nonneg _) (by norm_num : (0:ℝ)≤1)

theorem wickWeighted_cost (b:ℝ) (hb:0≤b) (hb':b≤1) {h a c:ℕ}
    (v:Form (d+d) (h+a)) (u:Form (d+d) (h+c)) :
    (∑ I:DetIndex (d+d) h, ‖∏ t∈I.val,wickD b t (wickPartner d t)‖*
       contractionLength v I * contractionLength u (wickPartnerDet d h I))≤
       Real.sqrt (((h+a).choose h:ℝ)*((h+c).choose h:ℝ))*Real.sqrt (normSq v)*Real.sqrt (normSq u) := by
  calc
    _ ≤ ∑ I:DetIndex (d+d) h, contractionLength v I * contractionLength u (wickPartnerDet d h I) := by
      apply Finset.sum_le_sum
      intro I _
      rw [mul_assoc]
      exact mul_le_of_le_one_left (by unfold contractionLength; positivity) (wickWeight_norm b hb hb' I.val)
    _ ≤ _ := contraction_family_cost v u (wickPartnerDet d h)

theorem wickCost_choose_bound (h a c J:ℕ) (ha:a≤2*J) (hc:c≤2*J) :
    Real.sqrt ((a.choose h:ℝ)*(c.choose h:ℝ)) ≤ (2*(J:ℝ))^h := by
  have ha' : (a.choose h:ℝ) ≤ (2*(J:ℝ))^h := by
    calc
      _ ≤ (a:ℝ)^h := by exact_mod_cast Nat.choose_le_pow a h
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast ha) _
  have hc' : (c.choose h:ℝ) ≤ (2*(J:ℝ))^h := by
    calc
      _ ≤ (c:ℝ)^h := by exact_mod_cast Nat.choose_le_pow c h
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hc) _
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · simpa [pow_two] using mul_le_mul ha' hc' (by positivity : (0:ℝ)≤c.choose h) (by positivity : (0:ℝ)≤(2*(J:ℝ))^h)

theorem wickCost_double_bound (h J:ℕ) :
    (∑ l∈Finset.range (h+1),(2*(J:ℝ))^l*(2*(J:ℝ))^(h-l))≤(8*(J:ℝ))^h := by
  have he : ∀ l∈Finset.range (h+1),(2*(J:ℝ))^l*(2*(J:ℝ))^(h-l)=(2*(J:ℝ))^h:=by
    intro l hl
    rw [←pow_add,show l+(h-l)=h by simp at hl; omega]
  rw [Finset.sum_congr rfl he,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  clear he
  have hh : h+1≤4^h := by
    induction h with
    | zero => simp
    | succ h ih =>
      rw [pow_succ]
      have hp : 0 < (4:ℕ)^h := by positivity
      omega
  calc
    _ ≤ (4:ℝ)^h*(2*(J:ℝ))^h := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hh
    _ = _ := by rw [←mul_pow]; ring

end
end YangEvenCuts
