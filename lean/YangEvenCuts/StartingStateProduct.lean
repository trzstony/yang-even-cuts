import YangEvenCuts.PhysicalGaussian

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wedgeFock_even_comm_all (x y:Reused.Fk (Fin d)) (hx:IsEvenFock x) :
    wedgeFock x y=wedgeFock y x := by
  ext S
  rw [wedgeFock_apply,wedgeFock_apply,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro J _
  unfold wedgeKernel
  by_cases h:Disjoint I J ∧ I∪J=S
  · rw [if_pos h,if_pos ⟨h.1.symm,by rw [Finset.union_comm]; exact h.2⟩]
    by_cases hi:Even J.card
    · rw [shuffleSign_swap J I h.1.symm,even_sign_mul _ _ hi,one_mul]
      ring
    · simp [hx J hi]
  · rw [if_neg h,if_neg (fun h'=>h ⟨h'.1.symm,by rw [Finset.union_comm]; exact h'.2⟩)]
    ring

theorem gradeEmbed_conj (k:ℕ) (f:Form d k) :
    conjFock (gradeEmbed f)=gradeEmbed (fun I=>star (f I)) := by
  ext S
  by_cases h:S.card=k <;> simp [conjFock,gradeEmbed_at,h]

theorem conjFock_wedge (x y:Reused.Fk (Fin d)) :
    conjFock (wedgeFock x y)=wedgeFock (conjFock x) (conjFock y) := by
  ext S
  change star (wedgeFock x y S)=_
  rw [wedgeFock_apply,wedgeFock_apply,star_sum]
  apply Finset.sum_congr rfl
  intro I _
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro J _
  have he:star (wedgeKernel I J S)=wedgeKernel I J S:=by unfold wedgeKernel; split_ifs <;> simp [star_shuffleSign]
  rw [star_mul,star_mul,he]
  change _ = wedgeKernel I J S * star (x I) * star (y J)
  ring

theorem blockTensor_smul_both (a b:ℂ) (x y:Reused.Fk (Fin d)) :
    blockTensor (a • x) (b • y)=(a*b) • blockTensor x y := by
  ext U
  rw [← blockUnion_split U,PiLp.smul_apply,blockTensor_apply,blockTensor_apply,PiLp.smul_apply,PiLp.smul_apply]
  simp [smul_eq_mul]
  ring

noncomputable def squaredFock (x:Reused.Fk (Fin d)) : Reused.Fk (Fin (d+d)) :=
  blockTensor x (conjFock x)

theorem squaredFock_wedge (x y:Reused.Fk (Fin d)) (hx:IsEvenFock x) :
    wedgeFock (squaredFock x) (squaredFock y)=squaredFock (wedgeFock x y) := by
  unfold squaredFock
  rw [blockWedge_even _ _ _ _ (by intro S h; simp [conjFock,hx S h]),conjFock_wedge]

theorem squaredFock_even (x:Reused.Fk (Fin d)) (hx:IsEvenFock x) : IsEvenFock (squaredFock x) :=
  blockTensor_even _ _ hx (by intro S h; simp [conjFock,hx S h])

theorem squaredFock_scale_grade {k:ℕ} (a:ℝ) (f:Form d k) :
    fockD (fun _:Fin (d+d)=>a) (squaredFock (gradeEmbed f))=
      (a:ℂ)^(2*k) • squaredFock (gradeEmbed f) := by
  have he:blockWeights (fun _:Fin d=>a) (fun _:Fin d=>a)=(fun _:Fin (d+d)=>a):=by
    funext i; refine Fin.addCases ?_ ?_ i
    · intro j; exact blockWeights_left _ _ j
    · intro j; exact blockWeights_right _ _ j
  unfold squaredFock
  rw [← he,blockTensor_weight,gradeEmbed_conj,fockD_const_grade,fockD_const_grade,blockTensor_smul_both,← pow_add]
  rw [show k+k=2*k by omega,← gradeEmbed_conj]

theorem physicalStartingState_factor {k:ℕ} (w:ℝ) (f:Form d k) :
    physicalStartingState w f=
      (((dilationG w)⁻¹:ℝ):ℂ)^(d-k) •
        wedgeFock (physicalCreationGaussian (fun _=>w)) (squaredFock (gradeEmbed f)) := by
  rw [physicalStartingState,physicalCreation_exp_wedge]
  rfl

theorem physicalStartingState_weighted {k:ℕ} (A w:ℝ) (f:Form d k) :
    fockD (fun _:Fin (d+d)=>A) (physicalStartingState w f)=
      ((((dilationG w)⁻¹:ℝ):ℂ)^(d-k)*(A:ℂ)^(2*k)) •
        wedgeFock (physicalCreationGaussian (fun _=>w*A*A)) (squaredFock (gradeEmbed f)) := by
  rw [physicalStartingState_factor,map_smul,fockD_wedge,fockD_physicalGaussian,squaredFock_scale_grade,
    wedgeFock_smul_right,smul_smul]

set_option maxHeartbeats 1000000 in
theorem physicalStartingState_product {k l:ℕ} (A B u v:ℝ) (f:Form d k) (g:Form d l) (hk:Even k) :
    wedgeFock (fockD (fun _:Fin (d+d)=>A) (physicalStartingState u f))
      (fockD (fun _:Fin (d+d)=>B) (physicalStartingState v g))=
      ((((dilationG u)⁻¹:ℝ):ℂ)^(d-k)*(A:ℂ)^(2*k)*
        ((((dilationG v)⁻¹:ℝ):ℂ)^(d-l)*(B:ℂ)^(2*l))) •
      wedgeFock (physicalCreationGaussian (fun _=>u*A*A+v*B*B)) (squaredFock (gradeEmbed (wedge f g))) := by
  rw [physicalStartingState_weighted,physicalStartingState_weighted,wedgeFock_smul_left,wedgeFock_smul_right,smul_smul]
  apply congrArg (fun q:Reused.Fk (Fin (d+d))=> ((((dilationG u)⁻¹:ℝ):ℂ)^(d-k)*(A:ℂ)^(2*k)*((((dilationG v)⁻¹:ℝ):ℂ)^(d-l)*(B:ℂ)^(2*l))) • q)
  let X:=squaredFock (gradeEmbed f)
  let Y:=squaredFock (gradeEmbed g)
  let E:=physicalCreationGaussian (fun _:Fin d=>u*A*A)
  let G:=physicalCreationGaussian (fun _:Fin d=>v*B*B)
  change wedgeFock (wedgeFock E X) (wedgeFock G Y)=
    wedgeFock (physicalCreationGaussian (fun _=>u*A*A+v*B*B)) (squaredFock (gradeEmbed (wedge f g)))
  have hX:IsEvenFock X:=squaredFock_even _ (gradeEmbed_even f hk)
  calc
    _ = wedgeFock E (wedgeFock (wedgeFock X G) Y) := by rw [wedgeFock_assoc,wedgeFock_assoc X G Y]
    _ = wedgeFock E (wedgeFock (wedgeFock G X) Y) := by rw [wedgeFock_even_comm_all X G hX]
    _ = wedgeFock (wedgeFock E G) (wedgeFock X Y) := by rw [wedgeFock_assoc G X Y,wedgeFock_assoc E G]
    _ = _ := by
      rw [physicalGaussian_add,squaredFock_wedge _ _ (gradeEmbed_even f hk)]
      apply congrArg (wedgeFock (physicalCreationGaussian (fun _=>u*A*A+v*B*B)))
      apply congrArg squaredFock
      ext S
      exact coefficientWedge_grade f g S

end
end YangEvenCuts
