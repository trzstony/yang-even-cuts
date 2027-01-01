import YangEvenCuts.PrimitiveProjection

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

noncomputable def primitiveRatio (d q i j:ℕ) : ℝ :=
    ((q-i).choose (j-i):ℝ)/((d-2*i).choose (j-i):ℝ)

theorem primitiveRatio_self (d q i:ℕ) : primitiveRatio d q i i=1 := by simp [primitiveRatio]

theorem primitiveRatio_nonneg (d q i j:ℕ) : 0≤primitiveRatio d q i j := by unfold primitiveRatio; positivity

theorem primitiveRatio_step (d q i j:ℕ) (hd:2*q≤d) (hi:i≤j) (hj:j<q) :
    primitiveRatio d q i (j+1)*((d:ℝ)-2*(i:ℝ)-(j-i:ℕ))=(q-j:ℕ)*primitiveRatio d q i j := by
  let a:=q-i
  let b:=d-2*i
  let k:=j-i
  have hka:k+1≤a:=by dsimp [a,k]; omega
  have hkb:k+1≤b:=by dsimp [b,k]; omega
  have hbpos:0<(b.choose k:ℝ):=by exact_mod_cast Nat.choose_pos (show k≤b by omega)
  have hb1:0<(b.choose (k+1):ℝ):=by exact_mod_cast Nat.choose_pos hkb
  have hA:((a.choose (k+1):ℝ))*((k:ℝ)+1)=(a.choose k:ℝ)*((a:ℝ)-(k:ℝ)):=by
    have h:=congrArg (fun n:ℕ=>(n:ℝ)) (Nat.choose_succ_right_eq a k)
    push_cast [Nat.cast_sub (show k≤a by omega)] at h
    exact h
  have hB:((b.choose (k+1):ℝ))*((k:ℝ)+1)=(b.choose k:ℝ)*((b:ℝ)-(k:ℝ)):=by
    have h:=congrArg (fun n:ℕ=>(n:ℝ)) (Nat.choose_succ_right_eq b k)
    push_cast [Nat.cast_sub (show k≤b by omega)] at h
    exact h
  have hcastb:(b:ℝ)=(d:ℝ)-2*(i:ℝ):=by dsimp [b]; push_cast [Nat.cast_sub (show 2*i≤d by omega)]; ring
  have hc':(q-j:ℕ)=(a:ℝ)-(k:ℝ):=by
    rw [show q-j=a-k by dsimp [a,k]; omega,Nat.cast_sub (show k≤a by omega)]
  unfold primitiveRatio
  rw [show j+1-i=k+1 by dsimp [k]; omega]
  change (a.choose (k+1):ℝ)/(b.choose (k+1):ℝ)*((d:ℝ)-2*(i:ℝ)-(k:ℝ))=(q-j:ℕ)*((a.choose k:ℝ)/(b.choose k:ℝ))
  rw [← hcastb,hc']
  field_simp [hbpos.ne',hb1.ne']
  have he:=congrArg₂ (·*·) hA.symm hB
  -- Cancel the common positive (k+1), retaining the exact rational ratio.
  calc
    (a.choose (k+1):ℝ) * ((b:ℝ)-(k:ℝ)) * (b.choose k:ℝ)
      = (a.choose (k+1):ℝ)*((b.choose (k+1):ℝ)*((k:ℝ)+1)):=by rw [hB]; ring
    _ = ((a:ℝ)-(k:ℝ))*(a.choose k:ℝ)*(b.choose (k+1):ℝ):=by rw [← mul_assoc,mul_comm (a.choose (k+1):ℝ) (b.choose (k+1):ℝ),mul_assoc,hA]; ring
    _ = _:=by ring

section
variable {d q:ℕ}

noncomputable def primitiveDividedRaise (v:CopyFock (Fin d)) (k:ℕ) : CopyFock (Fin d) :=
  ((k.factorial:ℂ)⁻¹) • ((primitiveU d^k) v)

theorem primitiveDividedRaise_zero (v:CopyFock (Fin d)) : primitiveDividedRaise v 0=v := by simp [primitiveDividedRaise]

theorem primitiveDividedRaise_lower (v:CopyFock (Fin d)) (i k:ℕ) (hv:MatrixLevel i v) (hp:primitiveC d v=0) :
    primitiveC d (primitiveDividedRaise v (k+1))=
      ((d:ℂ)-2*(i:ℂ)-(k:ℂ)) • primitiveDividedRaise v k := by
  unfold primitiveDividedRaise
  rw [map_smul,primitive_raise_lower v i hv hp k,smul_smul,smul_smul]
  congr 1
  rw [Nat.factorial_succ,Nat.cast_mul]
  field_simp [Nat.factorial_ne_zero]
  <;> ring

noncomputable def primitiveExpansionTerm (f:Form d q) (j i:ℕ) : CopyFock (Fin d) :=
  (primitiveRatio d q i j:ℂ) • primitiveDividedRaise (primitiveProjection d i (primitiveGramPower f i)) (j-i)

theorem primitiveExpansionTerm_self (f:Form d q) (i:ℕ) :
    primitiveExpansionTerm f i i=primitiveProjection d i (primitiveGramPower f i) := by
  simp [primitiveExpansionTerm,primitiveRatio_self,primitiveDividedRaise_zero]

theorem primitiveExpansionTerm_level (f:Form d q) (j i:ℕ) (hi:i≤j) :
    MatrixLevel j (primitiveExpansionTerm f j i) := by
  have h:=primitiveU_pow_level _ i (j-i) (primitiveProjection_mem (primitiveGramPower f i) i).1
  rw [show i+(j-i)=j by omega] at h
  intro S T hST
  rw [primitiveExpansionTerm,primitiveDividedRaise,PiLp.smul_apply,PiLp.smul_apply,h S T hST,smul_zero,smul_zero]

theorem primitiveExpansionTerm_lower (f:Form d q) (j i:ℕ) (hd:2*q≤d) (hi:i≤j) (hj:j<q) :
    primitiveC d (primitiveExpansionTerm f (j+1) i)=((q-j:ℕ):ℂ) • primitiveExpansionTerm f j i := by
  unfold primitiveExpansionTerm
  rw [map_smul,show j+1-i=(j-i)+1 by omega,primitiveDividedRaise_lower _ i _
    (primitiveProjection_mem (primitiveGramPower f i) i).1 (primitiveProjection_mem (primitiveGramPower f i) i).2,
    smul_smul,smul_smul]
  congr 1
  have h:=primitiveRatio_step d q i j hd hi hj
  exact_mod_cast h

end
end YangEvenCuts
