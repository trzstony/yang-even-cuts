import YangEvenCuts.MajoranaMultiExpansion
import YangEvenCuts.WickOrderedAdjoint
import YangEvenCuts.MajoranaZeroRows
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

/-- The actual spatial dimension of m copies with d modes per copy. -/
@[reducible] def multiDim (d:ℕ):ℕ→ℕ
  | 0=>0
  | m+1=>d+multiDim d m

theorem multiDim_eq (d m:ℕ):multiDim d m=m*d:=by induction m with
  | zero=>simp [multiDim]
  | succ m ih=>simp [multiDim,ih,Nat.succ_mul,add_comm]

noncomputable def multiProduct {d:ℕ} (f:ℕ→Reused.Fk (Fin d)) :
    (m:ℕ)→Reused.Fk (Fin (multiDim d m))
  | 0=>fockDelta ∅
  | m+1=>blockTensor (f 0) (multiProduct (fun j=>f (j+1)) m)

noncomputable def multiRowLabel {d:ℕ} (h:ℕ→ℝ) :
    (m:ℕ)→Fin (d+d)→MajoranaOp (multiDim d m)
  | 0=>fun _=>0
  | m+1=>multiMixedLabel (h 0:ℂ) (multiRowLabel (fun j=>h (j+1)) m)

noncomputable def multiMomentProduct {d:ℕ} (h:ℕ→ℝ) (f:ℕ→Reused.Fk (Fin d)) :
    ℕ→Reused.Fk (Fin (d+d))
  | 0=>fockDelta ∅
  | m+1=>wedgeFock (fockD (fun _=>h 0) (majoranaMomentFock (f 0)))
    (multiMomentProduct (fun j=>h (j+1)) (fun j=>f (j+1)) m)

theorem multiMomentProduct_even {d:ℕ} (h:ℕ→ℝ) (f:ℕ→Reused.Fk (Fin d)) (hf:∀ j,IsEvenFock (f j)) (m:ℕ):
    IsEvenFock (multiMomentProduct h f m):=by
  induction m generalizing h f with
  | zero =>
    intro S hS
    rw [multiMomentProduct,fockDelta_apply]
    have h:S≠∅:=fun he=>hS (by simp [he])
    simp [h]
  | succ m ih =>
    rw [multiMomentProduct]
    exact wedgeFock_even _ _ (fockD_even _ _ (majoranaMomentFock_even _ (hf 0))) (ih _ _ (fun j=>hf (j+1)))

/-- Expansion of the weighted label word in the actual tensor product of any
number of even inputs. No normalization assumption on the row is needed. -/
theorem multiRow_moment {d:ℕ} (h:ℕ→ℝ) (f:ℕ→Reused.Fk (Fin d)) (hf:∀ j,IsEvenFock (f j))
    (m:ℕ) (S:Finset (Fin (d+d))):
    Complex.I^(S.card/2)*⟪multiProduct f m,multiWord (multiRowLabel h m) S (multiProduct f m)⟫_ℂ=
      multiMomentProduct h f m S:=by
  induction m generalizing h f S with
  | zero =>
    rw [multiProduct,multiMomentProduct]
    by_cases hs:S=∅
    · subst S
      simp only [multiWord,Finset.sort_empty,List.map_nil,List.prod_nil,one_apply_eq_self,Finset.card_empty,Nat.zero_div,pow_zero,one_mul]
      rw [fockDelta_inner_left,fockDelta_apply]; rfl
    · have hL:S.sort (·≤·)≠[]:=by intro hh; exact hs (by simpa [hh] using (Finset.sort_toFinset S (·≤·)).symm)
      have hz:multiWord (multiRowLabel h 0) S=0:=by
        unfold multiWord
        cases he:S.sort (·≤·) with
        | nil => contradiction
        | cons j L => simp [multiRowLabel]
      rw [hz,LinearMap.zero_apply,inner_zero_right,mul_zero,fockDelta_apply,ite_eq_right hs]
  | succ m ih =>
    rw [multiProduct,multiRowLabel,multiMixed_action _ _ _ _ (hf 0),inner_sum,Finset.mul_sum,multiMomentProduct,wedgeFock_powerset]
    apply Finset.sum_congr rfl
    intro I hI
    let J:=S\I
    have hsub:=Finset.mem_powerset.mp hI
    have hcard:S.card=I.card+J.card:=by
      unfold J
      rw [Finset.card_sdiff_of_subset hsub]
      have hh:=Finset.card_le_card hsub
      omega
    let y:=multiProduct (fun j=>f (j+1)) m
    let B:=multiRowLabel (d:=d) (fun j=>h (j+1)) m
    let R:=multiMomentProduct (fun j=>h (j+1)) (fun j=>f (j+1)) m
    have hR:Complex.I^(J.card/2)*⟪y,multiWord B J y⟫_ℂ=R J:=ih _ _ (fun j=>hf (j+1)) J
    have hReven:IsEvenFock R:=multiMomentProduct_even _ _ (fun j=>hf (j+1)) _
    rw [multiMixedTerm,inner_smul_right,multiTensor_inner,fockD_apply,fockWeight_const]
    change Complex.I^(S.card/2)*(shuffleSign I J*(h 0:ℂ)^I.card*
      (⟪f 0,majoranaMonomial I (f 0)⟫_ℂ*⟪y,multiWord B J y⟫_ℂ))=
      shuffleSign I J*((h 0:ℂ)^I.card*(majoranaMoment (f 0) I:ℂ))*R J
    rw [majoranaMoment_ofReal (f 0) (hf 0),majoranaMomentC]
    change Complex.I^(S.card/2)*(shuffleSign I J*(h 0:ℂ)^I.card*
      (⟪f 0,majoranaMonomial I (f 0)⟫_ℂ*⟪y,multiWord B J y⟫_ℂ))=
      shuffleSign I J*((h 0:ℂ)^I.card*(Complex.I^(I.card/2)*⟪f 0,majoranaMonomial I (f 0)⟫_ℂ))*R J
    by_cases hi:Even I.card
    · by_cases hj:Even J.card
      · have hpow:S.card/2=I.card/2+J.card/2:=by obtain ⟨r,hr⟩:=hi; obtain ⟨s,hs⟩:=hj; omega
        rw [hpow,pow_add,←hR]
        ring
      · have hzero:R J=0:=hReven J hj
        have hz:⟪y,multiWord B J y⟫_ℂ=0:=(mul_eq_zero.mp (hR.trans hzero)).resolve_left (pow_ne_zero _ Complex.I_ne_zero)
        rw [hzero,hz]
        simp
    · have hz:⟪f 0,majoranaMonomial I (f 0)⟫_ℂ=0:=majorana_odd_moment_zero (f 0) (hf 0) I (Nat.not_even_iff_odd.mp hi)
      rw [hz]
      simp

end YangEvenCuts
