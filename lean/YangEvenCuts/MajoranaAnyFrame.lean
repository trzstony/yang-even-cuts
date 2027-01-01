import YangEvenCuts.FrameExteriorAnn
import YangEvenCuts.MajoranaMultiPhysical
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}
noncomputable def multiFrameAnn (e : Frame d) (a : Fin d) : EndOp (Reused.Fk (Fin d)) :=
  ∑ i, star (e.vec a (singletonIndex i)) • Reused.ann i

theorem multiFrameAnn_star (e : Frame d) (a : Fin d) :
    star (multiFrameAnn e a) = ∑ i, (e.vec a (singletonIndex i)) • star (Reused.ann i) := by
  simp [multiFrameAnn,star_sum,star_smul]

theorem multiFrameAnn_CAR (e : Frame d) :
    Reused.CAR (multiFrameAnn e) := by
  classical
  constructor
  · intro a b
    unfold multiFrameAnn
    simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm (f := fun i j =>
      (star (e.vec b (singletonIndex i)) * star (e.vec a (singletonIndex j))) •
        (Reused.ann j * Reused.ann i))]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    rw [mul_comm (star (e.vec b (singletonIndex j))) (star (e.vec a (singletonIndex i))),
      ← smul_add, (Reused.car_ann (ι := Fin d)).anti,smul_zero]
  · intro a b
    rw [multiFrameAnn_star]
    unfold multiFrameAnn
    simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm (f := fun i j =>
      ((e.vec b (singletonIndex i)) * star (e.vec a (singletonIndex j))) •
        (Reused.ann j * star (Reused.ann i)))]
    rw [← Finset.sum_add_distrib]
    have he (i : Fin d) :
        (∑ j, (e.vec b (singletonIndex j) * star (e.vec a (singletonIndex i))) •
          (Reused.ann i * star (Reused.ann j)) +
          ∑ j, (star (e.vec a (singletonIndex i)) * e.vec b (singletonIndex j)) •
          (star (Reused.ann j) * Reused.ann i)) =
          ((star (e.vec a (singletonIndex i)) * e.vec b (singletonIndex i))) • (1:EndOp (Reused.Fk (Fin d))) := by
      rw [← Finset.sum_add_distrib]
      simp_rw [mul_comm (e.vec b _) (star (e.vec a _)),← smul_add,
        (Reused.car_ann (ι := Fin d)).car]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ h; simp [Ne.symm h]
      · simp
    simp only [he,← Finset.sum_smul,frameCoord_inner]
    split_ifs <;> simp




noncomputable def multiFrameWord (e:Frame d) : List (Fin d) → Reused.Fk (Fin d)
  | [] => fockDelta ∅
  | i::L => star (multiFrameAnn e i) (multiFrameWord e L)

theorem multiFrameWord_ann_vacuum (e:Frame d) (i:Fin d) :
    multiFrameAnn e i (multiFrameWord e [])=0 := by
  rw [multiFrameWord,multiFrameAnn,LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [LinearMap.smul_apply,fockDelta_ann]
  simp

theorem multiFrameWord_ann_absent (e:Frame d) (i:Fin d) (L:List (Fin d))
    (hi:i∉L) : multiFrameAnn e i (multiFrameWord e L)=0 := by
  induction L with
  | nil => exact multiFrameWord_ann_vacuum e i
  | cons j L ih =>
    have hij:i≠j:=fun he=>hi (by simp [he])
    have hiL:i∉L:=fun h=>hi (by simp [h])
    rw [multiFrameWord,←mul_apply_eq_comp,car_mixed_neg (multiFrameAnn e) (multiFrameAnn_CAR e) i j hij,
      LinearMap.neg_apply,mul_apply_eq_comp,ih hiL,map_zero,neg_zero]

theorem multiFrameCre_anti (e:Frame d) (i j:Fin d) :
    star (multiFrameAnn e i)*star (multiFrameAnn e j)= -(star (multiFrameAnn e j)*star (multiFrameAnn e i)) := by
  have h:=congrArg star (car_anti_neg (multiFrameAnn e) (multiFrameAnn_CAR e) j i)
  simpa only [star_mul,star_neg] using h

theorem multiFrameWord_cre_present (e:Frame d) (i:Fin d) (L:List (Fin d))
    (hi:i∈L) : star (multiFrameAnn e i) (multiFrameWord e L)=0 := by
  induction L with
  | nil => simp at hi
  | cons j L ih =>
    by_cases hij:i=j
    · subst j
      have h:=congrArg star (car_sq_zero (multiFrameAnn e) (multiFrameAnn_CAR e) i)
      rw [star_mul,star_zero] at h
      rw [multiFrameWord,←mul_apply_eq_comp,h,LinearMap.zero_apply]
    · have hiL:i∈L:=by simpa [hij] using hi
      rw [multiFrameWord,←mul_apply_eq_comp,multiFrameCre_anti e i j,LinearMap.neg_apply,mul_apply_eq_comp,
        ih hiL,map_zero,neg_zero]

theorem multiFrameWord_norm (e:Frame d) (L:List (Fin d)) (hL:L.Nodup) :
    ‖multiFrameWord e L‖=1 := by
  induction L with
  | nil =>
    rw [multiFrameWord]
    have h:Inner.inner ℂ (fockDelta (∅:Finset (Fin d))) (fockDelta ∅)=1:=by rw [fockDelta_inner_left,fockDelta_apply,ite_eq_left rfl]
    have he:=congrArg Complex.re h
    have hr := inner_self_eq_norm_sq (𝕜:=ℂ) (fockDelta (∅:Finset (Fin d)))
    change Complex.re (Inner.inner ℂ (fockDelta (∅:Finset (Fin d))) (fockDelta ∅))=‖fockDelta (∅:Finset (Fin d))‖^2 at hr
    rw [hr] at he
    norm_num at he
    rcases he with he|he
    · exact he
    · have hh:=norm_nonneg (fockDelta (∅:Finset (Fin d)))
      linarith
  | cons i L ih =>
    have h:=car_ann_norms (multiFrameAnn e) (multiFrameAnn_CAR e) i (multiFrameWord e L)
    rw [multiFrameWord_ann_absent e i L (List.nodup_cons.mp hL).1,norm_zero,zero_pow (by decide),zero_add,ih (List.nodup_cons.mp hL).2] at h
    rw [multiFrameWord]
    exact le_antisymm (le_of_sq_le_sq (h.le.trans_eq (by norm_num)) (by norm_num))
      (le_of_sq_le_sq h.ge (norm_nonneg _))

theorem multiFrameWord_inner_zero_of_mem_notMem (e:Frame d) (i:Fin d) (L R:List (Fin d))
    (hi:i∈L) (hj:i∉R) : Inner.inner ℂ (multiFrameWord e L) (multiFrameWord e R)=0 := by
  have h:=congrArg (fun A:EndOp (Reused.Fk (Fin d))=>A (multiFrameWord e L)) ((multiFrameAnn_CAR e).car i i)
  rw [LinearMap.add_apply,mul_apply_eq_comp,mul_apply_eq_comp,multiFrameWord_cre_present e i L hi,
    map_zero,zero_add,ite_eq_left rfl,one_apply_eq_self] at h
  rw [←h,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_left,multiFrameWord_ann_absent e i R hj,inner_zero_right]




theorem multiFrameWord_sorted_inner (e:Frame d) (S T:Finset (Fin d)) :
    Inner.inner ℂ (multiFrameWord e S.sort) (multiFrameWord e T.sort)=if S=T then 1 else 0 := by
  classical
  by_cases h:S=T
  · subst T
    rw [ite_eq_left rfl,inner_self_eq_norm_sq_to_K,multiFrameWord_norm e _ (Finset.sort_nodup _ _)]
    norm_num
  · rw [ite_eq_right h]
    by_cases hst:S⊆T
    · obtain ⟨i,hi,hn⟩:=Finset.not_subset.mp (show ¬ T⊆S from fun ht=>h (Finset.Subset.antisymm hst ht))
      have hit:i∈T.sort:=(Finset.mem_sort (fun a b:Fin d=>a≤b)).mpr hi
      have his:i∉S.sort:=fun hh=>hn ((Finset.mem_sort (fun a b:Fin d=>a≤b)).mp hh)
      have hz:= @multiFrameWord_inner_zero_of_mem_notMem d e i (T.sort (fun a b=>a≤b)) (S.sort (fun a b=>a≤b)) hit his
      rw [←inner_conj_symm, hz,map_zero]
    · obtain ⟨i,hi,hn⟩:=Finset.not_subset.mp hst
      have his:i∈S.sort:=(Finset.mem_sort (fun a b:Fin d=>a≤b)).mpr hi
      have hit:i∉T.sort:=fun hh=>hn ((Finset.mem_sort (fun a b:Fin d=>a≤b)).mp hh)
      exact @multiFrameWord_inner_zero_of_mem_notMem d e i (S.sort (fun a b=>a≤b)) (T.sort (fun a b=>a≤b)) his hit




set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
theorem multiFrameWord_sorted_insert (e:Frame d) (i:Fin d) (S:Finset (Fin d)) :
    star (multiFrameAnn e i) (multiFrameWord e S.sort)=
      if i∈S then 0 else Reused.sg i S • multiFrameWord e (insert i S).sort := by
  classical
  by_cases hi:i∈S
  · rw [ite_eq_left hi]
    have hL:i∈S.sort:=(Finset.mem_sort (fun a b:Fin d=>a≤b)).mpr hi
    have hh := @multiFrameWord_cre_present d e i (S.sort (fun a b=>a≤b)) hL
    exact hh
  rw [ite_eq_right hi]
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases he:S=∅
    · subst S
      simp [multiFrameWord,Reused.sg]
    · let j:=S.min' (Finset.nonempty_iff_ne_empty.mpr he)
      let R:=S.erase j
      have hj:j∈S:=Finset.min'_mem _ _
      have hjR:j∉R:=Finset.notMem_erase _ _
      have hR:R⊂S:=Finset.erase_ssubset hj
      have hSR:insert j R=S:=Finset.insert_erase hj
      have hiR:i∉R:=fun h=>hi (Finset.mem_of_mem_erase h)
      have hij:i≠j:=fun h=>hi (h.symm ▸ hj)
      have hsort:S.sort=j::R.sort:=by
        conv_lhs => rw [←hSR]
        apply Finset.sort_insert
        · intro x hx
          exact Finset.min'_le S x (Finset.mem_of_mem_erase hx)
        · exact hjR
      have ihR:=ih R hR hiR
      by_cases hij' : i < j
      · have hsort':(insert i S).sort=i::S.sort:=by
          apply Finset.sort_insert
          · intro x hx
            exact hij'.le.trans (Finset.min'_le S x hx)
          · exact hi
        have hs:Reused.sg i S=1:=by
          unfold Reused.sg
          have hf : S.filter (fun x => x < i) = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro x hx
            exact (not_lt_of_ge (hij'.le.trans (Finset.min'_le S x (Finset.mem_filter.mp hx).1))) (Finset.mem_filter.mp hx).2
          simp [hf]
        rw [hsort',multiFrameWord,hs,one_smul]
      · have hji : j < i :=lt_of_le_of_ne (le_of_not_gt hij') (Ne.symm hij)
        have hsort':(insert i S).sort=j::(insert i R).sort:=by
          rw [←hSR,Finset.insert_comm]
          apply Finset.sort_insert
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl|hx
            · exact hji.le
            · exact Finset.min'_le S x (Finset.mem_of_mem_erase hx)
          · simp [hij.symm,hjR]
        have hsg:Reused.sg i S= -Reused.sg i R:=by
          rw [←hSR,Reused.sg_insert hjR,ite_eq_left hji,neg_one_mul]
        rw [hsort,multiFrameWord,←mul_apply_eq_comp,multiFrameCre_anti e i j,LinearMap.neg_apply,mul_apply_eq_comp,ihR,
          map_smul,hsort',multiFrameWord,hsg,neg_smul]




noncomputable def multiFrameExteriorMap (e:Frame d) : EndOp (Reused.Fk (Fin d)) where
  toFun x:=∑ S:Finset (Fin d),x S • multiFrameWord e S.sort
  map_add' x y:=by
    simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x:=by
    simp only [PiLp.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum,RingHom.id_apply]

theorem multiFrameExteriorMap_apply (e:Frame d) (x:Reused.Fk (Fin d)) :
    multiFrameExteriorMap e x=∑ S:Finset (Fin d),x S • multiFrameWord e S.sort := rfl

private theorem multiSum_basis_single {ι E:Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid E] [Module ℂ E] (u:ι→E) (i:ι) :
    (∑ j:ι,(if j=i then (1:ℂ) else 0) • u j)=u i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · simp

theorem multiFrameExteriorMap_delta (e:Frame d) (S:Finset (Fin d)) :
    multiFrameExteriorMap e (fockDelta S)=multiFrameWord e S.sort := by
  classical
  rw [multiFrameExteriorMap_apply]
  simp only [fockDelta_apply]
  have hh := multiSum_basis_single (ι:=Finset (Fin d)) (E:=Reused.Fk (Fin d)) (fun T=>multiFrameWord e T.sort) S
  exact hh

theorem multiFockDelta_expansion {d:ℕ} (x:Reused.Fk (Fin d)) :
    x=∑ S:Finset (Fin d),x S • fockDelta S := by
  classical
  ext T
  rw [WithLp.ofLp_sum,Finset.sum_apply,Finset.sum_eq_single T]
  · simp [PiLp.smul_apply,fockDelta_apply]
  · intro S _ h
    simp [PiLp.smul_apply,fockDelta_apply,Ne.symm h]
  · simp

private theorem multiOrthonormal_sum_inner {ι E:Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u:ι→E)
    (hu:∀ i j,Inner.inner ℂ (u i) (u j)=if i=j then 1 else 0) (c d:ι→ℂ) :
    Inner.inner ℂ (∑ i,c i • u i) (∑ i,d i • u i)=∑ i,star (c i)*d i := by
  rw [sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,hu]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ h; simp [Ne.symm h]
  · simp

theorem multiFrameExteriorMap_inner (e:Frame d) (x y:Reused.Fk (Fin d)) :
    Inner.inner ℂ (multiFrameExteriorMap e x) (multiFrameExteriorMap e y)=Inner.inner ℂ x y := by
  classical
  rw [multiFrameExteriorMap_apply,multiFrameExteriorMap_apply]
  rw [sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,multiFrameWord_sorted_inner]
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_eq_single S]
  · simp [RCLike.inner_apply,mul_comm]
  · intro T _ h
    simp [Ne.symm h]
  · simp


theorem multiFrameExteriorMap_norm (e:Frame d) (x:Reused.Fk (Fin d)) :
    ‖multiFrameExteriorMap e x‖=‖x‖ := by
  have h:=congrArg Complex.re (multiFrameExteriorMap_inner e x x)
  have hx := inner_self_eq_norm_sq (𝕜:=ℂ) x
  have hy := inner_self_eq_norm_sq (𝕜:=ℂ) (multiFrameExteriorMap e x)
  change (Inner.inner ℂ x x).re=‖x‖^2 at hx
  change (Inner.inner ℂ (multiFrameExteriorMap e x) (multiFrameExteriorMap e x)).re=‖multiFrameExteriorMap e x‖^2 at hy
  rw [hx,hy] at h
  exact le_antisymm (le_of_sq_le_sq h.le (norm_nonneg _)) (le_of_sq_le_sq h.ge (norm_nonneg _))

theorem multiFrameExteriorMap_vacuum (e:Frame d) :
    multiFrameExteriorMap e (fockDelta ∅)=fockDelta ∅:=by rw [multiFrameExteriorMap_delta,Finset.sort_empty,multiFrameWord]

theorem multiFrameExteriorMap_cre_delta (e:Frame d) (i:Fin d) (S:Finset (Fin d)) :
    multiFrameExteriorMap e (Reused.cre i (fockDelta S))=star (multiFrameAnn e i) (multiFrameExteriorMap e (fockDelta S)) := by
  rw [fockDelta_cre,multiFrameExteriorMap_delta,multiFrameWord_sorted_insert]
  split_ifs
  · exact map_zero _
  · rw [map_smul,multiFrameExteriorMap_delta]

theorem multiFrameExteriorMap_cre (e:Frame d) (i:Fin d) (x:Reused.Fk (Fin d)) :
    multiFrameExteriorMap e (Reused.cre i x)=star (multiFrameAnn e i) (multiFrameExteriorMap e x) := by
  conv_lhs => rw [multiFockDelta_expansion x]
  conv_rhs => rw [multiFockDelta_expansion x]
  simp only [map_sum,map_smul,multiFrameExteriorMap_cre_delta]

theorem multiFrameExteriorMap_word (e:Frame d) (L:List (Fin d)) :
    multiFrameExteriorMap e (physicalExteriorWord L)=multiFrameWord e L := by
  induction L with
  | nil=>exact multiFrameExteriorMap_vacuum e
  | cons i L ih=>rw [physicalExteriorWord_cons,multiFrameExteriorMap_cre,ih,multiFrameWord]




theorem multiFrameExteriorMap_surjective (e:Frame d) : Function.Surjective (multiFrameExteriorMap e) := by
  apply (LinearMap.injective_iff_surjective (f:=multiFrameExteriorMap e)).mp
  intro x y h
  have hh:‖multiFrameExteriorMap e (x-y)‖=0:=by rw [map_sub,h,sub_self,norm_zero]
  rw [multiFrameExteriorMap_norm,norm_eq_zero,sub_eq_zero] at hh
  exact hh

theorem multiFrameExteriorMap_ann (e:Frame d) (i:Fin d) (x:Reused.Fk (Fin d)) :
    multiFrameExteriorMap e (Reused.ann i x)=multiFrameAnn e i (multiFrameExteriorMap e x) := by
  apply ext_inner_right ℂ
  intro z
  obtain ⟨y,rfl⟩:=multiFrameExteriorMap_surjective e z
  rw [multiFrameExteriorMap_inner]
  calc
    Inner.inner ℂ (Reused.ann i x) y=Inner.inner ℂ x (Reused.cre i y):=by
      rw [←Reused.star_ann,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
    _ = Inner.inner ℂ (multiFrameExteriorMap e x) (multiFrameExteriorMap e (Reused.cre i y)):=
      (multiFrameExteriorMap_inner e _ _).symm
    _ = _ := by rw [multiFrameExteriorMap_cre,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]


theorem multiFrameExteriorMap_unitary (e:Frame d):
    star (multiFrameExteriorMap e)*multiFrameExteriorMap e=1 ∧
    multiFrameExteriorMap e*star (multiFrameExteriorMap e)=1:=by
  let U:=multiFrameExteriorMap e
  have hu:star U*U=1:=by
    apply LinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [mul_apply_eq_comp,one_apply_eq_self,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_left]
    exact multiFrameExteriorMap_inner e x y
  refine ⟨hu,?_⟩
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩:=multiFrameExteriorMap_surjective e z
  change (U*star U) (U x)=U x
  rw [←mul_apply_eq_comp,mul_assoc,hu,mul_one]

theorem multiFrameExteriorMap_conj_ann (e:Frame d) (i:Fin d):
    multiFrameExteriorMap e*Reused.ann i*star (multiFrameExteriorMap e)=multiFrameAnn e i:=by
  apply LinearMap.ext
  intro x
  simp only [mul_apply_eq_comp,multiFrameExteriorMap_ann]
  have H:=congrArg (fun A:MajoranaOp d=>A x) (multiFrameExteriorMap_unitary e).2
  rw [mul_apply_eq_comp,one_apply_eq_self] at H
  rw [H]

end
end YangEvenCuts
