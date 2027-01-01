import YangEvenCuts.InverseOrbit
import YangEvenCuts.FrameExteriorWedge
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 450000
variable {n:ℕ}

theorem inverseParityEigen {d:ℕ} (f:Reused.Fk (Fin d)) (e:ℕ):
    InverseFixedParity e f↔fockParity d f=(-1:ℂ)^e • f:=by
  constructor
  · intro hf
    ext S
    rw [fockParity,fockD_apply,fockWeight_const,PiLp.smul_apply]
    by_cases h:S.card%2=e%2
    · have he:(-1:ℂ)^S.card=(-1:ℂ)^e:=by
        by_cases hS:Even S.card
        · have he:Even e:=by rw [Nat.even_iff] at hS ⊢; omega
          rw [hS.neg_one_pow,he.neg_one_pow]
        · have hS':Odd S.card:=Nat.not_even_iff_odd.mp hS
          have he:Odd e:=by rw [Nat.odd_iff] at hS' ⊢; omega
          rw [hS'.neg_one_pow,he.neg_one_pow]
      simpa only [Complex.ofReal_neg,Complex.ofReal_one,he,smul_eq_mul]
    · simp [hf _ h]
  · intro hf S hS
    have hh:=congrArg (fun x:Reused.Fk (Fin d)=>x S) hf
    rw [fockParity,fockD_apply,fockWeight_const,PiLp.smul_apply] at hh
    by_cases h:Even S.card
    · have he:Odd e:=by rw [Nat.even_iff] at h; rw [Nat.odd_iff]; omega
      simp only [Complex.ofReal_neg,Complex.ofReal_one,h.neg_one_pow,he.neg_one_pow,one_mul,neg_one_smul] at hh
      linear_combination hh / 2
    · have ho:Odd S.card:=Nat.not_even_iff_odd.mp h
      have he:Even e:=by rw [Nat.odd_iff] at ho; rw [Nat.even_iff]; omega
      simp only [Complex.ofReal_neg,Complex.ofReal_one,ho.neg_one_pow,he.neg_one_pow,neg_one_mul,one_smul] at hh
      linear_combination -hh / 2

theorem inverse_frameParity (e:Frame (2*n)) (z:PlaneFock n) (p:ℕ) (hz:InverseFixedParity p z):
    InverseFixedParity p (frameExteriorMap e z):=by
  intro S hS
  rw [frameExteriorMap_apply,WithLp.ofLp_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro T hT
  by_cases h:T.card%2=p%2
  · have H:=frameWord_grade e T.sort S (by rw [Finset.length_sort]; omega)
    simp only [PiLp.smul_apply,H,smul_zero]
  · simp only [hz _ h,zero_smul,PiLp.zero_apply]

theorem inversePairParity_commute {d:ℕ} (i j:Fin d) (ζ:ℂ) (θ:ℝ):
    Commute (fockParity d) (inversePairRotation i j ζ θ):=by
  have h:Commute (fockParity d) (inversePairCreator i j):=by
    unfold Commute SemiconjBy inversePairCreator
    rw [←mul_assoc,fockParity_cre,neg_mul,mul_assoc,fockParity_cre,mul_neg,neg_neg,mul_assoc]
  have hs:Commute (fockParity d) (star (inversePairCreator i j)):=by
    have H:=congrArg star h.eq
    simp only [star_mul,fockParity_star] at H
    exact H.symm
  exact commute_generalRotation _ _ (h.smul_right _) (by rw [star_smul]; exact hs.smul_right _) _ _

theorem inverseOrbitGenerator_parity (A:EndOp (PlaneFock n)) (hA:InverseOrbitGenerator n A) (x:PlaneFock n)
    (p:ℕ) (hx:InverseFixedParity p x):InverseFixedParity p (A x)∨InverseFixedParity (p+1) (A x):=by
  cases hA with
  | mode e=>exact Or.inl (inverse_frameParity e x p hx)
  | toggle i=>
    right
    apply (inverseParityEigen _ _).2
    have h:=fockParity_majorana (d:=2*n) (Fin.castAdd (2*n) i)
    rw [majorana_left] at h
    rw [←mul_apply_eq_comp,h,LinearMap.neg_apply,mul_apply_eq_comp,(inverseParityEigen x p).1 hx,map_smul,pow_succ,mul_neg,mul_one,neg_smul]
  | plane i j hij ζ hζ θ=>
    left
    apply (inverseParityEigen _ _).2
    rw [←mul_apply_eq_comp,(inversePairParity_commute i j ζ θ).eq,mul_apply_eq_comp,(inverseParityEigen x p).1 hx,map_smul]


theorem inverseOrbit_fixed_parity (f x:PlaneFock n) (hf:InverseFixedParity 0 f) (hx:x∈inverseOrbit f):
    InverseFixedParity 0 x∨InverseFixedParity 1 x:=by
  let A:EndOp (PlaneFock n):=fockParity (2*n)
  let S:Set (PlaneFock n):={x|A x=x}∪{x|A x= -x}
  have hclosed:IsClosed S:=(isClosed_eq A.continuous_of_finiteDimensional continuous_id).union
    (isClosed_eq A.continuous_of_finiteDimensional continuous_neg)
  have hsub:{x|InverseOrbitReachable f x}⊆S:=by
    intro y hy
    change InverseOrbitReachable f y at hy
    have he:∃ p:ℕ,InverseFixedParity p y:=by
      induction hy with
      | start=>exact ⟨0,hf⟩
      | step B y hB hy ih=>
        obtain ⟨p,hp⟩:=ih
        rcases inverseOrbitGenerator_parity B hB y p hp with h|h
        · exact ⟨p,h⟩
        · exact ⟨p+1,h⟩
    obtain ⟨p,hp⟩:=he
    have hh: A y=(-1:ℂ)^p • y:=(inverseParityEigen y p).1 hp
    change A y=y∨A y= -y
    by_cases h:Even p
    · left; rw [hh,h.neg_one_pow,one_smul]
    · right; rw [hh,(Nat.not_even_iff_odd.mp h).neg_one_pow,neg_one_smul]
  have hh:A x=x∨A x= -x:=closure_minimal hsub hclosed hx
  rcases hh with h|h
  · left; apply (inverseParityEigen x 0).2; simpa using h
  · right; apply (inverseParityEigen x 1).2; simpa using h
end YangEvenCuts
