import YangEvenCuts.TwoCopyExchangeGeneral

namespace YangEvenCuts
open scoped BigOperators

/-- Four labels in the squared contraction coefficient (K,L,I,J).
The removed sets K,L must each avoid the two surviving sets I,J. -/
abbrev ExchangeLabels := Bool × Bool × Bool × Bool

def exchangeAdmissible (q:ExchangeLabels) : Bool :=
  !(q.1 && (q.2.2.1 || q.2.2.2)) &&
    !(q.2.1 && (q.2.2.1 || q.2.2.2))

def exchangeInput (q:ExchangeLabels) : Bool×Bool :=
  (q.1 || q.2.2.1,q.2.1 || q.2.2.2)

def exchangeOutput (q:ExchangeLabels) : Bool×Bool :=
  (q.1 || q.2.2.2,q.2.1 || q.2.2.1)

noncomputable def exchangeLabelWeight (a b:ℝ) (q:ExchangeLabels) : ℝ :=
  (if q.1 then a else 1)*(if q.2.1 then a else 1)*
    (if q.2.2.1 then b else 1)*(if q.2.2.2 then b else 1)

noncomputable def unsignedExchangeEntry (a b:ℝ) (s t:Bool×Bool) : ℝ :=
  if s=t then (if s.1=s.2 then 1 else a)
  else if s.1=t.2 ∧ s.2=t.1 then b else 0

/-- At a double occupied orbital there are exactly two contributions,
stationary from K,L and exchanged from I,J; their weights sum to one.
This identity is the exact local unsigned kernel after grouping the
four-set expansion by the two input and two output occupancies. -/
theorem exchangeLabel_local_sum (a b:ℝ) (hab:a^2+b^2=1) (s t:Bool×Bool) :
    (∑ q:ExchangeLabels, if exchangeAdmissible q ∧ exchangeInput q=s ∧ exchangeOutput q=t
      then exchangeLabelWeight a b q else 0) = unsignedExchangeEntry a b s t := by
  obtain ⟨s₁,s₂⟩ := s
  obtain ⟨t₁,t₂⟩ := t
  cases s₁ <;> cases s₂ <;> cases t₁ <;> cases t₂ <;>
    simp [Fintype.sum_prod_type,Fintype.sum_bool,exchangeAdmissible,exchangeInput,
      exchangeOutput,exchangeLabelWeight,unsignedExchangeEntry] <;> nlinarith

theorem exchangeWeights_normalized (w:ℝ) :
    (w/dilationG w)^2+((dilationG w)⁻¹)^2=1 := by
  have hg := dilationG_pos w
  have hs := dilationG_sq w
  field_simp [hg.ne']
  nlinarith

theorem exchangeLabel_dilation_sum (w:ℝ) (s t:Bool×Bool) :
    (∑ q:ExchangeLabels, if exchangeAdmissible q ∧ exchangeInput q=s ∧ exchangeOutput q=t
      then exchangeLabelWeight (w/dilationG w) (dilationG w)⁻¹ q else 0) =
      unsignedExchangeEntry (w/dilationG w) (dilationG w)⁻¹ s t :=
  exchangeLabel_local_sum _ _ (exchangeWeights_normalized w) _ _

end YangEvenCuts
