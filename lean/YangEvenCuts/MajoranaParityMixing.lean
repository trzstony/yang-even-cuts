import YangEvenCuts.MajoranaTwoOutput

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

def HasFockParity (x:Reused.Fk (Fin d)) (n:ℕ) : Prop :=
  fockParity d x=(-1:ℂ)^n • x

theorem HasFockParity.even (x:Reused.Fk (Fin d)) (hx:IsEvenFock x) : HasFockParity x 0 := by
  unfold HasFockParity
  rw [fockParity_even x hx,pow_zero,one_smul]

theorem HasFockParity.odd_moment_zero (x:Reused.Fk (Fin d)) (n:ℕ) (hx:HasFockParity x n)
    (S:Finset (Fin (d+d))) (ho:Odd S.card) : ⟪x,majoranaMonomial S x⟫_ℂ=0 := by
  let Q:=fockParity d
  have hQ:star Q*Q=1:=by unfold Q; rw [fockParity_star,fockParity_sq]
  have hanti:=congrArg (fun A:MajoranaOp d=>A x) (fockParity_monomial S)
  rw [ho.neg_one_pow,neg_one_smul] at hanti
  have he:Q (majoranaMonomial S x)= -((-1:ℂ)^n • majoranaMonomial S x):=by
    unfold HasFockParity at hx
    change Q (majoranaMonomial S x)=_
    simpa only [Q,mul_apply_eq_comp,LinearMap.neg_apply,hx,map_smul,PiLp.neg_apply] using hanti
  have hh:⟪Q x,Q (majoranaMonomial S x)⟫_ℂ=⟪x,majoranaMonomial S x⟫_ℂ:=by
    rw [← LinearMap.adjoint_inner_right,← LinearMap.star_eq_adjoint,← mul_apply_eq_comp,hQ,one_apply_eq_self]
  rw [show Q x=(-1:ℂ)^n • x from hx,he,inner_neg_right,inner_smul_left,inner_smul_right] at hh
  have hs:star ((-1:ℂ)^n)=(-1:ℂ)^n:=by simp [star_pow]
  have hp:(-1:ℂ)^n*(-1:ℂ)^n=1:=by rw [← mul_pow]; norm_num
  have h': ((-1:ℂ)^n)*(((-1:ℂ)^n)*⟪x,majoranaMonomial S x⟫_ℂ)=⟪x,majoranaMonomial S x⟫_ℂ:=by rw [← mul_assoc,hp,one_mul]
  change -(star ((-1:ℂ)^n)*((-1:ℂ)^n*⟪x,majoranaMonomial S x⟫_ℂ))=_ at hh
  rw [hs,h'] at hh
  linear_combination hh / (-2:ℂ)

theorem HasFockParity.moment_ofReal (x:Reused.Fk (Fin d)) (n:ℕ) (hx:HasFockParity x n)
    (S:Finset (Fin (d+d))) : (majoranaMoment x S:ℂ)=majoranaMomentC x S := by
  by_cases he:Even S.card
  · have hh:=congrArg Complex.im (majoranaMoment_real x S he)
    have hz:(majoranaMomentC x S).im=0:=by
      change -(majoranaMomentC x S).im=(majoranaMomentC x S).im at hh
      linarith
    apply Complex.ext <;> simp [majoranaMoment,hz]
  · unfold majoranaMoment majoranaMomentC
    rw [hx.odd_moment_zero x n S (Nat.not_even_iff_odd.mp he),mul_zero]
    simp

theorem HasFockParity.momentFock_even (x:Reused.Fk (Fin d)) (n:ℕ) (hx:HasFockParity x n) :
    IsEvenFock (majoranaMomentFock x) := by
  intro S hn
  change (majoranaMoment x S:ℂ)=0
  rw [HasFockParity.moment_ofReal x n hx,majoranaMomentC,HasFockParity.odd_moment_zero x n hx S (Nat.not_even_iff_odd.mp hn),mul_zero]

theorem fockParity_eigen_coord (x:Reused.Fk (Fin d)) (n:ℕ) :
    HasFockParity x n ↔ ∀ S:Finset (Fin d), (-1:ℂ)^S.card*x S=(-1:ℂ)^n*x S := by
  unfold HasFockParity
  constructor
  · intro h S
    have hh:=congrArg (fun z:Reused.Fk (Fin d)=>z S) h
    simpa only [fockParity,fockD_apply,fockWeight_const,Complex.ofReal_neg,Complex.ofReal_one,PiLp.smul_apply,smul_eq_mul] using hh
  · intro h
    ext S
    simpa only [fockParity,fockD_apply,fockWeight_const,Complex.ofReal_neg,Complex.ofReal_one,PiLp.smul_apply,smul_eq_mul] using h S

theorem firstOutputSlice_parity (z:Reused.Fk (Fin (d+d))) (n:ℕ) (hz:HasFockParity z n)
    (T:Finset (Fin d)) : HasFockParity (firstOutputSlice z T) (n+T.card) := by
  rw [fockParity_eigen_coord] at hz ⊢
  intro S
  have h:=hz (blockUnion S T)
  rw [blockUnion_card,pow_add] at h
  change (-1:ℂ)^S.card*z (blockUnion S T)=(-1:ℂ)^(n+T.card)*z (blockUnion S T)
  rw [pow_add]
  have hp:(-1:ℂ)^T.card*(-1:ℂ)^T.card=1:=by rw [← mul_pow]; norm_num
  calc
    _ = ((-1:ℂ)^T.card*(-1:ℂ)^T.card)*((-1:ℂ)^S.card*z (blockUnion S T)):=by rw [hp,one_mul]
    _ = (-1:ℂ)^T.card*(((-1:ℂ)^S.card*(-1:ℂ)^T.card)*z (blockUnion S T)):=by ring
    _ = _:=by rw [h]; ring

theorem fockParity_majoranaD_commute (i:Fin (d+d)) : Commute (fockParity (d+d)) (majoranaD i) := by
  unfold majoranaD
  rw [Commute,SemiconjBy,mul_assoc] 
  rw [← mul_assoc,fockParity_majorana,neg_mul,mul_assoc,fockParity_majorana,mul_neg,neg_neg,← mul_assoc]

theorem fockParity_rotationFactor_commute (θ:ℝ) (i:Fin (d+d)) :
    Commute (fockParity (d+d)) (majoranaRotationFactor θ i) := by
  unfold majoranaRotationFactor
  exact ((Commute.one_right _).smul_right _).add_right ((fockParity_majoranaD_commute i).smul_right _)

theorem fockParity_rotation_commute (θ:ℝ) :
    Commute (fockParity (d+d)) (majoranaRotation d θ) := by
  unfold majoranaRotation
  generalize (Finset.univ:Finset (Fin (d+d))) = S
  induction S using Finset.induction_on with
  | empty =>
    have h0:commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) (∅:Finset (Fin (d+d)))=1:=Finset.noncommProd_empty _ _
    rw [h0]; exact Commute.one_right _
  | insert i S hi ih =>
    rw [commutingProduct_insert _ _ _ _ hi]
    exact (fockParity_rotationFactor_commute θ i).mul_right ih

theorem majoranaRotation_preserves_parity (θ:ℝ) (z:Reused.Fk (Fin (d+d))) (n:ℕ) (hz:HasFockParity z n) :
    HasFockParity (majoranaRotation d θ z) n := by
  unfold HasFockParity at *
  rw [← mul_apply_eq_comp,(fockParity_rotation_commute (d:=d) θ).eq,mul_apply_eq_comp,hz,map_smul]

end
end YangEvenCuts
