import YangEvenCuts.MajoranaMultiRowPhysical
import YangEvenCuts.MajoranaAnyFrame
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

theorem multiOrbital_injective (d m:ℕ):Function.Injective (fun p:Fin m×Fin d=>multiOrbital d m p.1 p.2):=by
  induction m with
  | zero=>intro p q _; exact Fin.elim0 p.1
  | succ m ih=>
    rintro ⟨i,k⟩ ⟨j,l⟩
    revert k j l
    refine Fin.cases ?_ ?_ i
    · intro k j
      refine Fin.cases ?_ ?_ j
      · intro l h
        have H:Fin.castAdd (multiDim d m) k=Fin.castAdd (multiDim d m) l:=h
        have he:=Fin.castAdd_inj.mp H
        subst l
        rfl
      · intro j l h
        exact False.elim (castAdd_ne_natAdd k (multiOrbital d m j l) h)
    · intro i k j
      refine Fin.cases ?_ ?_ j
      · intro l h
        exact False.elim (castAdd_ne_natAdd l (multiOrbital d m i k) h.symm)
      · intro j l h
        have H:Fin.natAdd d (multiOrbital d m i k)=Fin.natAdd d (multiOrbital d m j l):=h
        have he:multiOrbital d m i k=multiOrbital d m j l:=by
          apply Fin.ext
          have hh:=congrArg Fin.val H
          simp only [Fin.val_natAdd] at hh
          omega
        have hij:(i,k)=(j,l):=ih he
        obtain ⟨rfl,rfl⟩:=Prod.mk.inj hij
        rfl

theorem multiOrbital_surjective (d m:ℕ):Function.Surjective (fun p:Fin m×Fin d=>multiOrbital d m p.1 p.2):=by
  induction m with
  | zero=>intro y; exact Fin.elim0 y
  | succ m ih=>
    intro y
    refine Fin.addCases ?_ ?_ y
    · intro k
      exact ⟨(0,k),rfl⟩
    · intro y
      obtain ⟨⟨i,k⟩,rfl⟩:=ih y
      exact ⟨(i.succ,k),rfl⟩

noncomputable def multiOrbitalEquiv (d m:ℕ):Fin m×Fin d≃Fin (multiDim d m):=
  Equiv.ofBijective (fun p=>multiOrbital d m p.1 p.2) ⟨multiOrbital_injective d m,multiOrbital_surjective d m⟩

/-- A real orthogonal mixing matrix, with rows corresponding to output copies. -/
def OrthogonalCopyRows {m:ℕ} (O:Matrix (Fin m) (Fin m) ℝ):Prop:=
  ∀ i j,∑ k,O i k*O j k=if i=j then 1 else 0


noncomputable def multiMixVec {m:ℕ} (d:ℕ) (O:Matrix (Fin m) (Fin m) ℝ)
    (i:Fin (multiDim d m)) : Form (multiDim d m) 1 :=
  fun I =>
    let p:=(multiOrbitalEquiv d m).symm i
    let q:=(multiOrbitalEquiv d m).symm ((singletonEquiv (multiDim d m)).symm I)
    if p.2=q.2 then (O p.1 q.1:ℂ) else 0

theorem multiMixVec_coord {m:ℕ} (d:ℕ) (O:Matrix (Fin m) (Fin m) ℝ)
    (a b:Fin m×Fin d):
    multiMixVec d O (multiOrbitalEquiv d m a) (singletonIndex (multiOrbitalEquiv d m b))=
      if a.2=b.2 then (O a.1 b.1:ℂ) else 0:=by
  unfold multiMixVec
  have he:(singletonEquiv (multiDim d m)).symm (singletonIndex (multiOrbitalEquiv d m b))=multiOrbitalEquiv d m b:=(singletonEquiv _).symm_apply_apply _
  rw [he,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem multiMixVec_orthonormal {m:ℕ} (d:ℕ) (O:Matrix (Fin m) (Fin m) ℝ) (hO:OrthogonalCopyRows O)
    (i j:Fin (multiDim d m)):
    inner (multiMixVec d O i) (multiMixVec d O j)=if i=j then 1 else 0:=by
  obtain ⟨a,rfl⟩:=(multiOrbitalEquiv d m).surjective i
  obtain ⟨b,rfl⟩:=(multiOrbitalEquiv d m).surjective j
  unfold inner
  rw [←(singletonEquiv (multiDim d m)).sum_comp,←(multiOrbitalEquiv d m).sum_comp]
  change (∑ p:Fin m×Fin d,star (multiMixVec d O (multiOrbitalEquiv d m a) (singletonIndex (multiOrbitalEquiv d m p)))*
    multiMixVec d O (multiOrbitalEquiv d m b) (singletonIndex (multiOrbitalEquiv d m p)))=_
  simp_rw [multiMixVec_coord]
  rw [Fintype.sum_prod_type]
  by_cases he:a.2=b.2
  · have H:(∑ z:Fin m,∑ k:Fin d,star (if a.2=k then (O a.1 z:ℂ) else 0)*(if b.2=k then (O b.1 z:ℂ) else 0))=
      ∑ z:Fin m,(O a.1 z:ℂ)*(O b.1 z:ℂ):=by
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_eq_single a.2]
      · simp [he]
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
    rw [H]
    by_cases ha:a.1=b.1
    · have hEq:a=b:=Prod.ext ha he
      rw [ite_eq_left (congrArg (multiOrbitalEquiv d m) hEq)]
      exact_mod_cast (show ∑ z:Fin m,O a.1 z*O b.1 z=1 by simpa [ha] using hO a.1 b.1)
    · have hEq:a≠b:=fun eq=>ha (congrArg Prod.fst eq)
      rw [ite_eq_right (fun eq=>hEq ((multiOrbitalEquiv d m).injective eq))]
      exact_mod_cast (show ∑ z:Fin m,O a.1 z*O b.1 z=0 by simpa [ha] using hO a.1 b.1)
  · have H:(∑ z:Fin m,∑ k:Fin d,star (if a.2=k then (O a.1 z:ℂ) else 0)*(if b.2=k then (O b.1 z:ℂ) else 0))=0:=by
      apply Finset.sum_eq_zero
      intro z _
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk:a.2=k
      · have hk':b.2≠k:=fun eq=>he (hk.trans eq.symm)
        simp [hk,hk']
      · simp [hk]
    rw [H]
    have hEq:a≠b:=fun eq=>he (congrArg Prod.snd eq)
    simp [hEq]

noncomputable def multiOrthogonalFrame {m:ℕ} (d:ℕ) (O:Matrix (Fin m) (Fin m) ℝ)
    (hO:OrthogonalCopyRows O):Frame (multiDim d m):=
  ⟨multiMixVec d O,multiMixVec_orthonormal d O hO⟩

/-- The exterior implementation of the real orthogonal mixing matrix.
The inverse frame action is used so that its pullback uses the rows of O. -/
noncomputable def multiOrthogonalUnitary {m:ℕ} (d:ℕ) (O:Matrix (Fin m) (Fin m) ℝ)
    (hO:OrthogonalCopyRows O):MajoranaOp (multiDim d m):=
  star (multiFrameExteriorMap (multiOrthogonalFrame d O hO))

theorem multiOrthogonalUnitary_unitary {m:ℕ} (d:ℕ) (O:Matrix (Fin m) (Fin m) ℝ)
    (hO:OrthogonalCopyRows O):
    star (multiOrthogonalUnitary d O hO)*multiOrthogonalUnitary d O hO=1 ∧
    multiOrthogonalUnitary d O hO*star (multiOrthogonalUnitary d O hO)=1:=by
  unfold multiOrthogonalUnitary
  rw [star_star]
  exact ⟨(multiFrameExteriorMap_unitary _).2,(multiFrameExteriorMap_unitary _).1⟩

theorem multiOrthogonalUnitary_ann {m:ℕ} (d:ℕ) (O:Matrix (Fin m) (Fin m) ℝ) (hO:OrthogonalCopyRows O)
    (i:Fin m) (k:Fin d):
    star (multiOrthogonalUnitary d O hO)*Reused.ann (multiOrbital d m i k)*multiOrthogonalUnitary d O hO=
      ∑ j:Fin m,(O i j:ℂ) • Reused.ann (multiOrbital d m j k):=by
  rw [multiOrthogonalUnitary,star_star,multiFrameExteriorMap_conj_ann,multiFrameAnn]
  rw [←(multiOrbitalEquiv d m).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  have H:multiOrbital d m i k=multiOrbitalEquiv d m (i,k):=rfl
  rw [H]
  change (∑ l:Fin d,star (multiMixVec d O (multiOrbitalEquiv d m (i,k)) (singletonIndex (multiOrbitalEquiv d m (j,l)))) •
    Reused.ann (multiOrbitalEquiv d m (j,l)))=_
  simp_rw [multiMixVec_coord]
  rw [Finset.sum_eq_single k]
  · simp only [ite_true,Complex.star_def,Complex.conj_ofReal]
    rfl
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

theorem sharp_many_copy_rotation {d m:ℕ} (O:Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (hO:OrthogonalCopyRows O)
    (f:ℕ→Reused.Fk (Fin d)) (hf:∀ j,IsEvenFock (f j)) (hfn:∀j,‖f j‖=1)
    (g:Reused.Fk (Fin d)) (hg:IsEvenFock g) (hgn:‖g‖=1)
    (h:ℕ→ℝ) (hh:∀ j:Fin (m+1),h j=O 0 j):
    let U:=multiOrthogonalUnitary d O hO
    let L:=(List.range (m+1)).map (fun j=>(h j,f j))
    (multiOutputProbability (e:=multiDim d m) g (U (multiProduct f (m+1))):ℂ)=
      ((2:ℂ)^d)⁻¹*⟪majoranaMomentFock g,majoranaDilationProduct L⟫_ℂ ∧
    multiOutputProbability (e:=multiDim d m) g (U (multiProduct f (m+1)))≤
      Real.sqrt ((L.map (fun p=>majoranaRotationReturn p.2 (2*Real.arcsin (|p.1|/Real.sqrt 2)))).prod):=by
  dsimp only
  have hn:∑ j:Fin (m+1),h j^2=1:=by simp_rw [hh,pow_two]; simpa using hO 0 0
  obtain ⟨hU,hU'⟩:=multiOrthogonalUnitary_unitary d O hO
  apply multiRow_probability_bound h f hf hfn g hg hgn m hn _ hU hU'
  intro k
  simp_rw [hh]
  exact multiOrthogonalUnitary_ann d O hO 0 k

end YangEvenCuts
