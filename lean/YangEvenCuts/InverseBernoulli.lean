import YangEvenCuts.InversePairedProduct
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {n:ℕ}

noncomputable def inverseBernoulliMass (p:Fin n→ℝ) (I:Finset (Fin n)):ℝ:=
  (∏ i∈I,p i)*(∏ i∈Iᶜ,(1-p i))

theorem inverseBernoulli_nonneg (p:Fin n→ℝ) (hp:∀ i,0≤p i∧p i≤1) (I:Finset (Fin n)):
    0 ≤ inverseBernoulliMass p I:=
  mul_nonneg (Finset.prod_nonneg (fun i _=>(hp i).1)) (Finset.prod_nonneg (fun i _=>sub_nonneg.mpr (hp i).2))

theorem inverseBernoulli_sum (p:Fin n→ℝ):
    ∑ I:Finset (Fin n),inverseBernoulliMass p I=1:=by
  unfold inverseBernoulliMass
  rw [←Fintype.prod_add]
  simp

theorem inverseBernoulli_include (p:Fin n→ℝ) (K:Finset (Fin n)):
    ∑ I:Finset (Fin n),(if K⊆I then inverseBernoulliMass p I else 0)=∏ i∈K,p i:=by
  let q:=fun i:Fin n=>if i∈K then 0 else 1-p i
  have he:(∑ I:Finset (Fin n),(if K⊆I then inverseBernoulliMass p I else 0))=
      ∑ I:Finset (Fin n),(∏ i∈I,p i)*(∏ i∈Iᶜ,q i):=by
    apply Finset.sum_congr rfl
    intro I hI
    by_cases h:K⊆I
    · rw [ite_eq_left h,inverseBernoulliMass]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      unfold q
      rw [ite_eq_right (fun hk=>Finset.mem_compl.mp hi (h hk))]
    · rw [ite_eq_right h]
      obtain ⟨i,hi,hn⟩:=Finset.not_subset.mp h
      rw [Finset.prod_eq_zero (Finset.mem_compl.mpr hn) (show q i=0 by simp [q,hi]),mul_zero]
  rw [he,←Fintype.prod_add]
  have he' : (∏ i:Fin n,(p i+q i)) = ∏ i:Fin n,if i∈K then p i else 1:=by
    apply Finset.prod_congr rfl
    intro i hi
    by_cases hk:i∈K <;> simp [q,hk]
  rw [he',Finset.prod_ite]
  simp

theorem inverseBernoulli_mean (p:Fin n→ℝ):
    ∑ I:Finset (Fin n),inverseBernoulliMass p I*(I.card:ℝ)=∑ i:Fin n,p i:=by
  have hcard (I:Finset (Fin n)):(I.card:ℝ)=∑ i:Fin n,if i∈I then (1:ℝ) else 0:=by
    rw [←Finset.sum_filter]
    simp
  simp_rw [hcard,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have H:=inverseBernoulli_include p {i}
  rw [Finset.prod_singleton] at H
  rw [←H]
  apply Finset.sum_congr rfl
  intro I hI
  by_cases h:i∈I <;> simp [h,Finset.singleton_subset_iff]

theorem inverseBernoulli_second (p:Fin n→ℝ):
    ∑ I:Finset (Fin n),inverseBernoulliMass p I*(I.card:ℝ)^2=
      (∑ i:Fin n,p i)^2+∑ i:Fin n,p i*(1-p i):=by
  have hcard (I:Finset (Fin n)):(I.card:ℝ)=∑ i:Fin n,if i∈I then (1:ℝ) else 0:=by
    rw [←Finset.sum_filter]
    simp
  have hh:(∑ I:Finset (Fin n),inverseBernoulliMass p I*(I.card:ℝ)^2)=
      ∑ i:Fin n,∑ j:Fin n,if i=j then p i else p i*p j:=by
    simp_rw [hcard,pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    have H:=inverseBernoulli_include p {i,j}
    have H1:(∏ k∈({i,j}:Finset (Fin n)),p k)=if i=j then p i else p i*p j:=by
      by_cases he:i=j
      · subst j; simp
      · simp [he,Finset.prod_insert,Finset.mem_singleton]
    rw [H1] at H
    rw [←H]
    apply Finset.sum_congr rfl
    intro I hI
    by_cases h:i∈I <;> by_cases h':j∈I <;> simp [h,h',Finset.insert_subset_iff,Finset.singleton_subset_iff]
  rw [hh,pow_two,Finset.sum_mul]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hE:(∑ j:Fin n,if i=j then p i else p i*p j)=
      ∑ j:Fin n,(p i*p j+if i=j then p i*(1-p i) else 0):=by
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h:i=j
    · subst j; simp; ring
    · simp [h]
  have hsingle:(∑ j:Fin n,if i=j then p i*(1-p i) else 0)=p i*(1-p i):=by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hne; simp [Ne.symm hne]
    · simp
  rw [hE,Finset.sum_add_distrib,←Finset.mul_sum,hsingle]

theorem inverseBernoulli_variance (p:Fin n→ℝ):
    let μ:=∑ i:Fin n,p i
    ∑ I:Finset (Fin n),inverseBernoulliMass p I*((I.card:ℝ)-μ)^2=
      ∑ i:Fin n,p i*(1-p i):=by
  let μ:=∑ i:Fin n,p i
  change ∑ I:Finset (Fin n),inverseBernoulliMass p I*((I.card:ℝ)-μ)^2=_
  have he (I:Finset (Fin n)):inverseBernoulliMass p I*((I.card:ℝ)-μ)^2=
    inverseBernoulliMass p I*(I.card:ℝ)^2-2*μ*(inverseBernoulliMass p I*(I.card:ℝ))+μ^2*inverseBernoulliMass p I:=by ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,inverseBernoulli_second,inverseBernoulli_mean,inverseBernoulli_sum]
  change μ^2+_ -2*μ*μ+μ^2*1=_
  ring

end YangEvenCuts
