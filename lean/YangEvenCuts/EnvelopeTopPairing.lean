import YangEvenCuts.EnvelopeFractionWeights
import YangEvenCuts.VolumeTransfer

namespace YangEvenCuts
open scoped BigOperators

theorem wedgeFock_top_coeff {d:ℕ} (x y:Reused.Fk (Fin d)) :
    wedgeFock x y Finset.univ=
      ∑ I:Finset (Fin d),shuffleSign I (Finset.univ\I)*x I*y (Finset.univ\I) := by
  rw [wedgeFock_apply]
  apply Finset.sum_congr rfl
  intro I hI
  rw [Finset.sum_eq_single (Finset.univ\I)]
  · unfold wedgeKernel
    have hd:Disjoint I (Finset.univ\I) := Finset.disjoint_left.mpr (fun j hj hk=>(Finset.mem_sdiff.mp hk).2 hj)
    have hu:I∪(Finset.univ\I)=Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    rw [if_pos ⟨hd,hu⟩]
  · intro J hJ hne
    unfold wedgeKernel
    rw [if_neg]
    · ring
    · intro h
      apply hne
      ext j
      have hh : j∈I ∪ J := by rw [h.2]; exact Finset.mem_univ _
      have hdis : ¬(j∈I ∧ j∈J):=fun hh=>Finset.disjoint_left.mp h.1 hh.1 hh.2
      simp only [Finset.mem_sdiff,Finset.mem_univ,true_and]
      rw [Finset.mem_union] at hh
      tauto
  · simp

theorem shuffleSign_norm_one {d:ℕ} (I J:Finset (Fin d)) :
    ‖shuffleSign I J‖=1 := by simp [shuffleSign,norm_pow]

theorem wedgeFock_top_bound {d:ℕ} (x y:Reused.Fk (Fin d)) :
    ‖wedgeFock x y Finset.univ‖≤‖x‖*‖y‖ := by
  rw [wedgeFock_top_coeff]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,shuffleSign_norm_one,one_mul]
  have h:=Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) Finset.univ
    (fun I:Finset (Fin d)=>‖x I‖) (fun I=>‖y (Finset.univ\I)‖)
  have he:(∑ I:Finset (Fin d),‖y (Finset.univ\I)‖^2)=‖y‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    let equiv : Finset (Fin d) ≃ Finset (Fin d) :=
      { toFun:=fun I=>Finset.univ\I,invFun:=fun I=>Finset.univ\I,
        left_inv:=by intro I; ext i; simp,
        right_inv:=by intro I; ext i; simp }
    exact Fintype.sum_equiv equiv _ _ (fun _=>rfl)
  rw [← EuclideanSpace.norm_sq_eq,he] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact h

theorem fullVolume_pair_bound {d:ℕ} (x y z:Reused.Fk (Fin d)) :
    ‖fullVolume x y z‖≤‖wedgeFock x y‖*‖z‖ :=
  wedgeFock_top_bound (wedgeFock x y) z

theorem fockWeight_const {d:ℕ} (a:ℝ) (S:Finset (Fin d)) :
    fockWeight (fun _=>a) S=(a:ℂ)^S.card := by simp [fockWeight]

theorem fockD_const_grade {d p:ℕ} (a:ℝ) (x:Form d p) :
    fockD (fun _=>a) (gradeEmbed x)=(a:ℂ)^p • gradeEmbed x := by
  ext S
  rw [fockD_apply,fockWeight_const]
  change (a:ℂ)^S.card*gradeEmbed x S=(a:ℂ)^p*gradeEmbed x S
  by_cases hs:S.card=p
  · rw [hs]
  · simp [gradeEmbed_support x S hs]

theorem gradeEmbed_even {d k:ℕ} (x:Form d k) (hk:Even k) : IsEvenFock (gradeEmbed x) := by
  intro S hs
  exact gradeEmbed_support x S (fun he=>hs (he.symm ▸ hk))

theorem weightedGrade_const {d p:ℕ} (a:ℝ) (x:Form d p) :
    weightGrade (fun _=>a) x=(a:ℂ)^p • x := by
  funext S
  simp [weightGrade,fockWeight_const,S.property]

theorem constant_weight_wedge_bound {d p q:ℕ} (u v:ℝ) (hu:0<u) (hv:0<v)
    (x:Form d p) (y:Form d q) (hp:Even p) (hq:Even q) :
    (weightedA u v)^(2*p)*(weightedB u v)^(2*q)*normSq (wedge x y)≤
      (dilationG u)^d*normSq x*normSq y := by
  have H:=weightedWedge_even (fun _ :Fin d=>u) (fun _=>v) (gradeEmbed x) (gradeEmbed y)
    (fun _=>hu) (fun _=>hv) (gradeEmbed_even x hp) (gradeEmbed_even y hq)
  rw [fockD_const_grade,fockD_const_grade,wedgeFock_smul_left,wedgeFock_smul_right,
    wedgeFock_grade,norm_smul,norm_smul,mul_pow,mul_pow,norm_pow,norm_pow,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (show 0≤weightedA u v from Real.sqrt_nonneg _),abs_of_nonneg (show 0≤weightedB u v from Real.sqrt_nonneg _),
    ← pow_mul,← pow_mul,gradeEmbed_norm,gradeEmbed_norm,gradeEmbed_norm,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin] at H
  simpa [Nat.mul_comm,mul_assoc] using H

end YangEvenCuts
