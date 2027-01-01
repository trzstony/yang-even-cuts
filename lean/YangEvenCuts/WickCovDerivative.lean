import YangEvenCuts.WickDerivativeMatrix
import YangEvenCuts.WickCostBounds

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

noncomputable def wickDprime (b:ℝ) (M:Matrix (WickLabel d) (WickLabel d) ℂ) :
    Matrix (WickLabel d) (WickLabel d) ℂ :=
  fun a c=>(∑ t,M t a*wickD b t c)+(∑ t,M t c*wickD b a t)

theorem wickDprime_two (b:ℝ) (M:Matrix (WickLabel d) (WickLabel d) ℂ)
    (a c:WickLabel d) :
    wickDprime b M a c=M (wickPartner d c) a*wickD b (wickPartner d c) c+
      M (wickPartner d a) c*wickD b a (wickPartner d a) := by
  classical
  unfold wickDprime
  congr 1
  · rw [Finset.sum_eq_single (wickPartner d c)]
    · intro t _ h
      rw [wickD_partner_support b t c (by intro e;apply h;rw [e,wickPartner_involutive]),mul_zero]
    · simp
  · rw [Finset.sum_eq_single (wickPartner d a)]
    · intro t _ h
      rw [wickD_partner_support b a t h,mul_zero]
    · simp

theorem wickDprime_entry_bound (b:ℝ) (hb:0≤b) (hb':b≤1) (M:Matrix (WickLabel d) (WickLabel d) ℂ)
    (a c:WickLabel d) :
    ‖wickDprime b M a c‖≤‖M (wickPartner d c) a‖+‖M (wickPartner d a) c‖ := by
  rw [wickDprime_two]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have ha:=wickD_partner_norm b hb hb' a
  have hc:=wickD_partner_norm b hb hb' (wickPartner d c)
  rw [wickPartner_involutive] at hc
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hc) (mul_le_of_le_one_right (norm_nonneg _) ha)

theorem wickDprime_HS (b:ℝ) (hb:0≤b) (hb':b≤1) (M:Matrix (WickLabel d) (WickLabel d) ℂ) :
    wickHSsq (wickDprime b M)≤4*wickHSsq M := by
  unfold wickHSsq
  have h₁:(∑ a:WickLabel d,∑ c:WickLabel d,‖M (wickPartner d c) a‖^2)=∑ a:WickLabel d,∑ c:WickLabel d,‖M a c‖^2:=by
    rw [Finset.sum_comm]
    exact Fintype.sum_equiv (wickPartnerEquiv d) _ _ (fun c=>rfl)
  have h₂:(∑ a:WickLabel d,∑ c:WickLabel d,‖M (wickPartner d a) c‖^2)=∑ a:WickLabel d,∑ c:WickLabel d,‖M a c‖^2:=
    Fintype.sum_equiv (wickPartnerEquiv d) _ _ (fun a=>rfl)
  calc
    _ ≤ ∑ a:WickLabel d,∑ c:WickLabel d,2*(‖M (wickPartner d c) a‖^2+‖M (wickPartner d a) c‖^2) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro c _
      have h:=wickDprime_entry_bound b hb hb' M a c
      calc
        _ ≤ (‖M (wickPartner d c) a‖+‖M (wickPartner d a) c‖)^2 :=
          pow_le_pow_left₀ (norm_nonneg _) h _
        _ ≤ _:=by nlinarith [sq_nonneg (‖M (wickPartner d c) a‖-‖M (wickPartner d a) c‖)]
    _ = _:=by simp only [←Finset.mul_sum,Finset.sum_add_distrib,h₁,h₂]; ring

end
end YangEvenCuts
