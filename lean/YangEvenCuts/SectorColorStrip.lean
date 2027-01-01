import YangEvenCuts.SectorColorRetention
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 850000
variable {n:ℕ}
abbrev SectorLabel (n:ℕ):=Finset (Fin (2*n))→Finset (Fin n)
abbrev SectorRecover (n:ℕ):=Finset (Fin n)→Finset (Fin (2*n))→Finset (Fin n)

noncomputable def sectorStrip (f:SectorLabel n) (g:SectorRecover n) (P:Finset (Fin n)) (x:PlaneFock n):PlaneFock n:=
  WithLp.toLp 2 (fun M=>let S:=M∪pairCoords (g P M); if f S=P ∧ subsetSingles S=M then x S else 0)

theorem sectorStrip_apply (f:SectorLabel n) (g:SectorRecover n) (P:Finset (Fin n)) (x:PlaneFock n) (M:Finset (Fin (2*n))):
    sectorStrip f g P x M=(if f (M∪pairCoords (g P M))=P ∧ subsetSingles (M∪pairCoords (g P M))=M
      then x (M∪pairCoords (g P M)) else 0):=rfl

theorem sectorStrip_pure (f:SectorLabel n) (g:SectorRecover n) (P:Finset (Fin n)) (x:PlaneFock n) (j:ℕ)
    (hx:sectorSinglesDegree j x):sectorPure j (sectorStrip f g P x):=by
  intro M hM
  rw [sectorStrip_apply] at hM
  split_ifs at hM with H
  · rw [←H.2]
    exact ⟨hx _ hM,sectorSingle_valid _⟩
  · exact False.elim (hM rfl)

theorem sectorStrip_recovered (f:SectorLabel n) (g:SectorRecover n)
    (hrec:∀ S,g (f S) (subsetSingles S)=sectorFullPlanes S)
    (x:PlaneFock n) (S:Finset (Fin (2*n))):
    sectorStrip f g (f S) x (subsetSingles S)=x S:=by
  rw [sectorStrip_apply,hrec,sectorFull_singles_union]
  simp

theorem sectorStrip_norm (f:SectorLabel n) (g:SectorRecover n)
    (hrec:∀ S,g (f S) (subsetSingles S)=sectorFullPlanes S) (x:PlaneFock n):
    ∑ P:Finset (Fin n),‖sectorStrip f g P x‖^2=‖x‖^2:=by
  classical
  simp only [EuclideanSpace.norm_sq_eq]
  rw [←Fintype.sum_prod_type (fun p : Finset (Fin n) × Finset (Fin (2*n)) => ‖sectorStrip f g p.1 x p.2‖^2)]
  let F:=fun S:Finset (Fin (2*n))=>(f S,subsetSingles S)
  let A:Finset (Finset (Fin n)×Finset (Fin (2*n))):=Finset.univ.image F
  have hF:Function.Injective F:=by
    intro S T H
    have H1:f S=f T:=congrArg Prod.fst H
    have H2:subsetSingles S=subsetSingles T:=congrArg Prod.snd H
    have H3:sectorFullPlanes S=sectorFullPlanes T:=by rw [←hrec S,H1,H2,hrec]
    rw [←sectorFull_singles_union S,←sectorFull_singles_union T,H2,H3]
  let G:Finset (Fin n)×Finset (Fin (2*n))→ℝ:=fun p=>‖sectorStrip f g p.1 x p.2‖^2
  change (∑ p,G p)=_
  have he:(∑ p,G p)=∑ p∈A,G p:=by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p hp hn
    unfold G
    rw [sectorStrip_apply]
    have H:¬(f (p.2∪pairCoords (g p.1 p.2))=p.1∧subsetSingles (p.2∪pairCoords (g p.1 p.2))=p.2):=by
      intro H
      exact hn (Finset.mem_image.mpr ⟨p.2∪pairCoords (g p.1 p.2),Finset.mem_univ _,Prod.ext H.1 H.2⟩)
    simp [H]
  rw [he]
  unfold A
  rw [Finset.sum_image (fun S _ T _ H=>hF H)]
  apply Finset.sum_congr rfl
  intro S hS
  unfold G F
  rw [sectorStrip_recovered f g hrec]

noncomputable def sectorStripX (P:Finset (Fin n)) (x:PlaneFock n):PlaneFock n:=
  sectorStrip sectorFullPlanes (fun P _=>P) P x

noncomputable def sectorStripY (D P:Finset (Fin n)) (x:PlaneFock n):PlaneFock n:=
  sectorStrip (sectorColorA D) (fun P M=>P\sectorUsedPlanes M) P x

noncomputable def sectorStripZ (D P:Finset (Fin n)) (x:PlaneFock n):PlaneFock n:=
  sectorStrip (sectorColorB D) (fun P M=>Finset.univ\(P∪sectorUsedPlanes M)) P x

theorem sectorStripX_norm (x:PlaneFock n):∑ P:Finset (Fin n),‖sectorStripX P x‖^2=‖x‖^2:=
  sectorStrip_norm sectorFullPlanes (fun P _=>P) (fun _=>rfl) x

theorem sectorStripY_norm (D:Finset (Fin n)) (x:PlaneFock n):∑ P:Finset (Fin n),‖sectorStripY D P x‖^2=‖x‖^2:=
  sectorStrip_norm (sectorColorA D) (fun P M=>P\sectorUsedPlanes M) (sectorColorA_recover D) x

theorem sectorStripZ_norm (D:Finset (Fin n)) (x:PlaneFock n):∑ P:Finset (Fin n),‖sectorStripZ D P x‖^2=‖x‖^2:=
  sectorStrip_norm (sectorColorB D) (fun P M=>Finset.univ\(P∪sectorUsedPlanes M)) (sectorColorB_recover D) x

end YangEvenCuts
