import YangEvenCuts.InverseOddSpan
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {d:ℕ}

noncomputable def inverseOddOp (a c:Fin d→ℂ):MajoranaOp d:=
  (∑ i,a i • Reused.ann i)+(∑ i,c i • Reused.cre i)

theorem inverseOddOp_mem (a c:Fin d→ℂ):inverseOddOp a c∈inverseOddSpan d:=by
  unfold inverseOddOp
  exact (inverseOddSpan d).add_mem ((inverseOddSpan d).sum_mem (fun i _=>(inverseOddSpan d).smul_mem _ (inverseOdd_ann i)))
    ((inverseOddSpan d).sum_mem (fun i _=>(inverseOddSpan d).smul_mem _ (inverseOdd_cre i)))

noncomputable def inverseOddLinear (d:ℕ):((Fin d→ℂ)×(Fin d→ℂ))→ₗ[ℂ] MajoranaOp d where
  toFun p:=inverseOddOp p.1 p.2
  map_add' x y:=by
    change inverseOddOp (x.1+y.1) (x.2+y.2)=_
    simp only [inverseOddOp,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    abel
  map_smul' c x:=by
    change inverseOddOp (c • x.1) (c • x.2)=_
    simp only [inverseOddOp,Pi.smul_apply,smul_eq_mul,smul_add,Finset.smul_sum,smul_smul,RingHom.id_apply]

theorem inverseOdd_repr (A:MajoranaOp d) (hA:A∈inverseOddSpan d):
    ∃ a c:Fin d→ℂ,inverseOddOp a c=A:=by
  have hsub:inverseOddSpan d≤LinearMap.range (inverseOddLinear d):=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine Fin.addCases ?_ ?_ i
    · intro k
      refine ⟨(fun j=>if j=k then 1 else 0,fun j=>if j=k then 1 else 0),?_⟩
      change inverseOddOp _ _=_
      rw [majorana_left,majoranaPlus,Reused.star_ann]
      simp [inverseOddOp,Finset.sum_ite_eq,add_comm]
    · intro k
      refine ⟨(fun j=>if j=k then -Complex.I else 0,fun j=>if j=k then Complex.I else 0),?_⟩
      change inverseOddOp _ _=_
      rw [majorana_right,majoranaMinus,Reused.star_ann]
      simp only [inverseOddOp,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true,smul_sub,neg_smul]
      abel
  obtain ⟨p,hp⟩:=hsub hA
  exact ⟨p.1,p.2,hp⟩

theorem inverseOddOp_ann_extract (a c:Fin d→ℂ) (i:Fin d):
    inverseOddOp a c (fockDelta {i}) ∅=a i:=by
  rw [inverseOddOp,LinearMap.add_apply,PiLp.add_apply,LinearMap.sum_apply,LinearMap.sum_apply,WithLp.ofLp_sum,WithLp.ofLp_sum,Finset.sum_apply,Finset.sum_apply]
  simp only [LinearMap.smul_apply,PiLp.smul_apply,Reused.ann_apply,Reused.cre_apply,Finset.notMem_empty,if_false,Reused.sg,
    Finset.filter_empty,Finset.card_empty,pow_zero,one_mul,fockDelta_apply,smul_eq_mul,mul_zero,Finset.sum_const_zero,add_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

theorem inverseOddOp_cre_extract (a c:Fin d→ℂ) (i:Fin d):
    inverseOddOp a c (fockDelta ∅) {i}=c i:=by
  rw [inverseOddOp,LinearMap.add_apply,PiLp.add_apply,LinearMap.sum_apply,LinearMap.sum_apply,WithLp.ofLp_sum,WithLp.ofLp_sum,Finset.sum_apply,Finset.sum_apply]
  simp only [LinearMap.smul_apply]
  have h0:(∑ j:Fin d,(a j • Reused.ann j (fockDelta ∅)) {i})=0:=by
    apply Finset.sum_eq_zero
    intro j hj
    rw [fockDelta_ann]
    simp
  rw [h0,zero_add,Finset.sum_eq_single i]
  · simp [PiLp.smul_apply,Reused.cre_apply,Reused.sg,fockDelta_apply]
  · intro j _ h
    simp [PiLp.smul_apply,Reused.cre_apply,h]
  · simp

theorem inverseOddOp_cre_only_annihilator (c:Fin d→ℂ) (f:Reused.Fk (Fin d)) (hf:f ∅≠0)
    (h:inverseOddOp 0 c f=0):c=0:=by
  funext i
  have H:=congrArg (fun x:Reused.Fk (Fin d)=>x {i}) h
  rw [inverseOddOp,LinearMap.add_apply,PiLp.add_apply,LinearMap.sum_apply,LinearMap.sum_apply,WithLp.ofLp_sum,WithLp.ofLp_sum,Finset.sum_apply,Finset.sum_apply] at H
  simp only [Pi.zero_apply,zero_smul,PiLp.zero_apply,Finset.sum_const_zero,zero_add] at H
  rw [Finset.sum_eq_single i] at H
  · simp [LinearMap.smul_apply,PiLp.smul_apply,Reused.cre_apply,Reused.sg] at H
    exact H.resolve_right hf
  · intro j _ hji
    simp [LinearMap.smul_apply,PiLp.smul_apply,Reused.cre_apply,hji]
  · simp
end YangEvenCuts
