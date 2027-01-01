import YangEvenCuts.RigiditySeparatedScalar
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 900000

theorem rigidity_sum_injective_sq {ι:Type*} (S:Finset ι) (m:ℕ) (f:ι→ℕ) (x:ℕ→ℝ)
    (hf:∀ i∈S,f i< m) (hinj:∀ i∈S,∀ j∈S,f i=f j→i=j):
    ∑ i∈S,(x (f i))^2≤∑ k∈Finset.range m,(x k)^2:=by
  classical
  have H:∑ i∈S,(x (f i))^2=∑ k∈S.image f,(x k)^2:=by rw [Finset.sum_image]; exact hinj
  rw [H]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (hf i hi)
  · intro i hi hnot
    positivity

theorem rigidity_offset_cs (m:ℕ) (S:Finset (ℕ×ℕ)) (y z:ℕ→ℝ)
    (hy:∀ k,0≤y k) (hz:∀ k,0≤z k)
    (hf:∀ i∈S,i.1< m∧i.2< m)
    (hinj1:∀ i∈S,∀ j∈S,i.1=j.1→i=j) (hinj2:∀ i∈S,∀ j∈S,i.2=j.2→i=j):
    ∑ i∈S,y i.1*z i.2≤Real.sqrt (∑ k∈Finset.range m,(y k)^2)*Real.sqrt (∑ l∈Finset.range m,(z l)^2):=by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _)),Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))]
  exact (Finset.sum_mul_sq_le_sq_mul_sq S (fun i=>y i.1) (fun i=>z i.2)).trans
    (mul_le_mul (rigidity_sum_injective_sq S m Prod.fst y (fun i hi=>(hf i hi).1) hinj1)
      (rigidity_sum_injective_sq S m Prod.snd z (fun i hi=>(hf i hi).2) hinj2)
      (Finset.sum_nonneg (fun _ _=>sq_nonneg _)) (Finset.sum_nonneg (fun _ _=>sq_nonneg _)))

theorem rigidity_band_sum (m j:ℕ) (S:Finset (ℕ×ℕ)) (y z:ℕ→ℝ)
    (hy:∀ k,0≤y k) (hz:∀ k,0≤z k)
    (hf:∀ i∈S,i.1< m∧i.2< m∧i.1≤ i.2+j∧i.2≤ i.1+j):
    ∑ i∈S,y i.1*z i.2≤(2*(j:ℝ)+1)*Real.sqrt (∑ k∈Finset.range m,(y k)^2)*Real.sqrt (∑ l∈Finset.range m,(z l)^2):=by
  classical
  let g:ℕ×ℕ→ℕ:=fun i=>i.2+j-i.1
  have hg:∀ i∈S,g i∈Finset.range (2*j+1):=by
    intro i hi
    have H:=hf i hi
    apply Finset.mem_range.mpr
    dsimp [g]
    omega
  rw [←Finset.sum_fiberwise_of_maps_to hg]
  calc
    _≤∑ d∈Finset.range (2*j+1),Real.sqrt (∑ k∈Finset.range m,(y k)^2)*Real.sqrt (∑ l∈Finset.range m,(z l)^2):=by
      apply Finset.sum_le_sum
      intro d hd
      apply rigidity_offset_cs m _ y z hy hz
      · intro i hi
        have H:=hf i (Finset.mem_filter.mp hi).1
        exact ⟨H.1,H.2.1⟩
      · intro i hi k hk h
        have hi1:=Finset.mem_filter.mp hi
        have hk1:=Finset.mem_filter.mp hk
        have Hi:=hf i hi1.1
        have Hk:=hf k hk1.1
        have hei:g i=d:=hi1.2
        have hek:g k=d:=hk1.2
        dsimp [g] at hei hek
        exact Prod.ext h (by omega)
      · intro i hi k hk h
        have hi1:=Finset.mem_filter.mp hi
        have hk1:=Finset.mem_filter.mp hk
        have Hi:=hf i hi1.1
        have Hk:=hf k hk1.1
        have hei:g i=d:=hi1.2
        have hek:g k=d:=hk1.2
        dsimp [g] at hei hek
        exact Prod.ext (by omega) h
    _=_:=by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; push_cast; ring

end YangEvenCuts
