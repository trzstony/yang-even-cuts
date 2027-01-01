import YangEvenCuts.WickInductionScale

namespace YangEvenCuts
open scoped BigOperators
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def wickMultiplicity {s:ℕ} (f:Fin s→ι) (i:ι) : ℕ := (List.ofFn f).count i

theorem wickMultiplicity_cons {s:ℕ} (f:Fin s→ι) (i k:ι) :
    wickMultiplicity (Fin.cons k f) i=wickMultiplicity f i+if i=k then 1 else 0 := by
  unfold wickMultiplicity
  rw [List.ofFn_succ]
  by_cases h:i=k
  · subst i; simp [List.count_cons,add_comm]
  · simp [List.count_cons,h,Ne.symm h,add_comm]

theorem wickList_count_sum (L:List ι) : (∑ i:ι,L.count i)=L.length := by
  induction L with
  | nil => simp
  | cons k L ih =>
    have h (i:ι): (k::L).count i=L.count i+if i=k then 1 else 0:=by
      by_cases h:i=k
      · subst i; simp [List.count_cons,add_comm]
      · simp [List.count_cons,h,Ne.symm h,add_comm]
    simp_rw [h,Finset.sum_add_distrib,ih]
    simp [List.length_cons]

theorem wickMultiplicity_sum {s:ℕ} (f:Fin s→ι) :
    (∑ i:ι,wickMultiplicity f i)=s := by
  unfold wickMultiplicity
  rw [wickList_count_sum,List.length_ofFn]

noncomputable def wickMomentTerm (g:ι→ℝ) {s:ℕ} (f:Fin s→ι) : ℝ :=
    (∏ a:Fin s,g (f a))*(∏ i:ι,((wickMultiplicity f i).factorial:ℝ))

noncomputable def wickFamilyMoment (g:ι→ℝ) (s:ℕ) : ℝ := ∑ f:Fin s→ι,wickMomentTerm g f

theorem wickMomentTerm_nonneg (g:ι→ℝ) (hg:∀ i,0≤g i) {s:ℕ} (f:Fin s→ι) :
    0≤wickMomentTerm g f:=by unfold wickMomentTerm; exact mul_nonneg (Finset.prod_nonneg (fun i _=>hg (f i))) (by positivity)

theorem wickMomentTerm_cons (g:ι→ℝ) {s:ℕ} (f:Fin s→ι) (k:ι) :
    wickMomentTerm g (Fin.cons k f)=g k*((wickMultiplicity f k:ℝ)+1)*wickMomentTerm g f := by
  classical
  unfold wickMomentTerm
  rw [Fin.prod_univ_succ,Fin.cons_zero]
  simp only [Fin.cons_succ]
  have hfac:(∏ i:ι,((wickMultiplicity (Fin.cons k f) i).factorial:ℝ))=
      ((wickMultiplicity f k:ℝ)+1)*(∏ i:ι,((wickMultiplicity f i).factorial:ℝ)) := by
    calc
      _ = ∏ i:ι, (if i=k then (wickMultiplicity f k:ℝ)+1 else 1)*((wickMultiplicity f i).factorial:ℝ):=by
        apply Finset.prod_congr rfl
        intro i _
        rw [wickMultiplicity_cons]
        by_cases hi:i=k
        · subst i
          simp [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
        · simp [hi]
      _ = _:=by rw [Finset.prod_mul_distrib]; simp
  rw [hfac]
  ring

theorem wickFamilyMoment_succ (g:ι→ℝ) (s:ℕ) :
    wickFamilyMoment g (s+1)=∑ f:Fin s→ι,wickMomentTerm g f*(∑ i:ι,g i*((wickMultiplicity f i:ℝ)+1)) := by
  classical
  unfold wickFamilyMoment
  rw [show (∑ f:Fin (s+1)→ι,wickMomentTerm g f)=∑ p:ι×(Fin s→ι),wickMomentTerm g (Fin.cons p.1 p.2) from
    (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s+1)=>ι)) _ _ (fun p=>rfl)).symm,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [wickMomentTerm_cons]
  ring

theorem wickFamilyMoment_rec (g:ι→ℝ) (lam:ℝ) (hg:∀ i,0≤g i)
    (hs:∑ i,g i=1) (hlam:∀ i,g i≤lam) (s:ℕ) :
    wickFamilyMoment g (s+1)≤(1+(s:ℝ)*lam)*wickFamilyMoment g s := by
  rw [wickFamilyMoment_succ,wickFamilyMoment,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro f _
  rw [mul_comm (1+(s:ℝ)*lam)]
  apply mul_le_mul_of_nonneg_left _ (wickMomentTerm_nonneg g hg f)
  have ht: (∑ i:ι,(wickMultiplicity f i:ℝ))=s:=by exact_mod_cast wickMultiplicity_sum f
  simp_rw [mul_add,mul_one]
  rw [Finset.sum_add_distrib,hs]
  have hh: (∑ i:ι,g i*(wickMultiplicity f i:ℝ))≤lam*s:=by
    calc
      _ ≤ ∑ i:ι,lam*(wickMultiplicity f i:ℝ):=Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (hlam i) (by positivity))
      _ = _:=by rw [←Finset.mul_sum,ht]
  linarith

end
end YangEvenCuts
