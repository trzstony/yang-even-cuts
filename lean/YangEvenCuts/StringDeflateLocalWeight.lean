import YangEvenCuts.StringDeflateBound
import YangEvenCuts.SubsetOneBodyDiagonal
import YangEvenCuts.SubsetOmission
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n m:ℕ}

theorem stringLocal_embedding_exists (S:Finset (Fin n)) (h:S.card=m):
    ∃ e:Fin m↪Fin n,(Finset.univ:Finset (Fin m)).map e=S:=by
  classical
  let e:Fin m≃S:=(S.equivFinOfCardEq h).symm
  let f:Fin m↪Fin n:=e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨f,?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,hji⟩:=Finset.mem_map.mp hi
    change (e j).val=i at hji
    rw [←hji]
    exact (e j).property
  · intro hi
    exact Finset.mem_map.mpr ⟨e.symm ⟨i,hi⟩,Finset.mem_univ _,by change (e (e.symm ⟨i,hi⟩)).val=i; rw [Equiv.apply_symm_apply]⟩

theorem stringLocal_subsetElem (e:Fin m↪Fin n) (S:Finset (Fin n))
    (he:(Finset.univ:Finset (Fin m)).map e=S) (t:Fin n→ℝ) (k:ℕ):
    subsetElem Finset.univ (fun i=>t (e i)) k=subsetElem S t k:=by
  unfold subsetElem
  rw [←he,Finset.powersetCard_map,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro I hI
  change _=∏ i∈I.map e,t i
  rw [Finset.prod_map]

theorem stringLocal_subsetMass (e:Fin m↪Fin n) (S:Finset (Fin n))
    (he:(Finset.univ:Finset (Fin m)).map e=S) (t:Fin n→ℝ):
    (∑ i:Fin m,t (e i))=∑ i∈S,t i:=by rw [←he,Finset.sum_map]

theorem stringLocal_avoid_mass (S:Finset (Fin n)) (t:Fin n→ℝ) (ht:∀ i,0≤t i) (k:ℕ)
    (hk:0<subsetElem Finset.univ t k):
    sectorNormSq S k (fun I=>subsetQ t k (pairCoords I))=subsetElem S t k/subsetElem Finset.univ t k:=by
  unfold sectorNormSq subsetElem
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro I hI
  rw [subsetQ_coeff_normSq t ht k hk I (Finset.mem_powersetCard.mp hI).2]
  rfl

noncomputable def stringLocalWeights (e:Fin m↪Fin n) (S:Finset (Fin n)) (t:Fin n→ℝ):Fin m→ℝ:=
  fun i=>t (e i)/(∑ j∈S,t j)

theorem stringLocalWeights_sum (e:Fin m↪Fin n) (S:Finset (Fin n)) (t:Fin n→ℝ)
    (he:(Finset.univ:Finset (Fin m)).map e=S) (hM:0<∑ i∈S,t i):
    ∑ i,stringLocalWeights e S t i=1:=by
  unfold stringLocalWeights
  rw [←Finset.sum_div,stringLocal_subsetMass e S he,div_self hM.ne']

theorem stringLocalWeights_nonneg (e:Fin m↪Fin n) (S:Finset (Fin n)) (t:Fin n→ℝ)
    (ht:∀ i,0≤t i) (hM:0<∑ i∈S,t i) (i:Fin m):0≤stringLocalWeights e S t i:=
  div_nonneg (ht _) hM.le

theorem stringLocalWeights_form (e:Fin m↪Fin n) (S:Finset (Fin n)) (t:Fin n→ℝ)
    (ht:∀ i,0≤t i) (hM:0<∑ i∈S,t i):
    inversePairForm (fun i=>Real.sqrt (stringLocalWeights e S t i))=
      ((Real.sqrt (∑ j∈S,t j):ℂ)⁻¹) • inversePairForm (fun i=>Real.sqrt (t (e i))):=by
  unfold inversePairForm
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [smul_smul]
  congr 1
  unfold stringLocalWeights
  change (Real.sqrt (t (e i)/(∑ j∈S,t j)):ℂ)=_
  rw [Real.sqrt_div (ht _)]
  push_cast
  ring

theorem stringLocalWeights_unit (e:Fin m↪Fin n) (S:Finset (Fin n)) (t:Fin n→ℝ)
    (he:(Finset.univ:Finset (Fin m)).map e=S) (ht:∀ i,0≤t i) (hM:0<∑ i∈S,t i):
    IsUnit (inversePairForm (fun i=>Real.sqrt (stringLocalWeights e S t i))):=by
  unfold IsUnit
  rw [inversePairForm_normSq]
  simp only [Real.sq_sqrt (stringLocalWeights_nonneg e S t ht hM _)]
  exact stringLocalWeights_sum e S t he hM

theorem stringLocalWeights_elem (e:Fin m↪Fin n) (S:Finset (Fin n)) (t:Fin n→ℝ)
    (he:(Finset.univ:Finset (Fin m)).map e=S) (k:ℕ):
    subsetElem Finset.univ (stringLocalWeights e S t) k=
      (∑ j∈S,t j)⁻¹^k*subsetElem S t k:=by
  have H:stringLocalWeights e S t=(fun i=>(∑ j∈S,t j)⁻¹*t (e i)):=by funext i; unfold stringLocalWeights; rw [div_eq_mul_inv,mul_comm]
  rw [H,subsetElem_scale,stringLocal_subsetElem e S he]

theorem stringLocalWeights_c_sq (e:Fin m↪Fin n) (S:Finset (Fin n)) (t:Fin n→ℝ)
    (he:(Finset.univ:Finset (Fin m)).map e=S) (hm:0<m) (ht:∀ i,0≤t i) (hM:0<∑ i∈S,t i)
    (k:ℕ) (hk:k≤m):
    stringC (inversePairForm (fun i=>Real.sqrt (stringLocalWeights e S t i))) k^2=
      subsetElem S t k/((m.choose k:ℝ)*((∑ j∈S,t j)/(m:ℝ))^k):=by
  rw [stringC_sq _ _ hm hk,subset_power_normSq _ (stringLocalWeights_nonneg e S t ht hM),stringLocalWeights_elem e S t he]
  unfold subsetFlat
  have hM0:(∑ j∈S,t j)≠0:=hM.ne'
  have hm0:(m:ℝ)≠0:=by positivity
  rw [div_pow,div_pow,inv_pow]
  have Hm:((∑ j∈S,t j):ℝ)^k≠0:=pow_ne_zero _ hM0
  have Hn:(m:ℝ)^k≠0:=pow_ne_zero _ hm0
  have Hc:(m.choose k:ℝ)≠0:=by exact_mod_cast (Nat.choose_pos hk).ne'
  field_simp [Hm,Hn,Hc]
  <;> ring

end YangEvenCuts
