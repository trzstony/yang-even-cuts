import YangEvenCuts.TransportFourierCost
import YangEvenCuts.TransportVolumeFourier
import YangEvenCuts.TransportLogWindow
namespace YangEvenCuts
open scoped BigOperators
section
variable {ι:Type} [Fintype ι]
theorem transportCost_supported (S:Set (ℝ × ℝ)) (hzero:(0:ℝ × ℝ)∈S)
    (f:ℝ × ℝ→ℂ) (M:ℝ) (hf:TransportFourierCost S f M)
    (C:ι→ℂ) (v:ι→ℝ × ℝ) (hv:∀ i,v i∉S→C i=0)
    (ρ:ℝ) (hρ:0≤ρ) (h:∀ u,‖transportFunctional C v (transportCharacter u)‖≤ρ):
    ‖transportFunctional C v f‖≤ρ*M:=by
  classical
  let v':=fun i=>if v i∈S then v i else 0
  have hm (i:ι):v' i∈S:=by unfold v'; split_ifs <;> assumption
  have he (F:ℝ × ℝ→ℂ):transportFunctional C v' F=transportFunctional C v F:=by
    unfold transportFunctional
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi:v i∈S
    · simp [v',hi]
    · simp [v',hi,hv i hi]
  rw [←he]
  apply hf.2 ι C v' hm ρ hρ
  intro u
  rw [he]
  exact h u
end

def transportBox (eps:ℝ):Set (ℝ × ℝ):={p | |p.1|≤2*eps ∧ |p.2|≤2*eps}
theorem transportBox_zero (eps:ℝ) (he:0≤eps):(0:ℝ × ℝ)∈transportBox eps:=by
  change |(0:ℝ)|≤2*eps ∧ |(0:ℝ)|≤2*eps
  simp [he]

section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
theorem transportComponent_of_outside (A:EndOp E) (x:E) (R eps:ℝ)
    (hx:pairCentralProj A R eps x=x) (i:Fin (Module.finrank ℂ E))
    (hi:¬ (1-eps≤gramEigenvalues A i/R ∧ gramEigenvalues A i/R≤1+eps)):
    transportComponent A x i=0:=by
  have h:=congrArg (fun y:E=>(gramBasis A).repr y i) hx
  rw [pairCentralProj_repr,if_neg hi] at h
  unfold transportComponent
  rw [←h,zero_smul]
end

section
variable {d:ℕ}
local notation "H" => Reused.Fk (Fin d)
theorem transportVolumeCoeff_outside_box (A B C V U Z:EndOp H) (x y z:H)
    (R S T D eps:ℝ) (he:0≤eps) (he1:eps≤1/2)
    (hx:pairCentralProj A R eps x=x) (hy:pairCentralProj B S eps y=y) (hz:pairCentralProj C T eps z=z)
    (p:Fin (Module.finrank ℂ H) × Fin (Module.finrank ℂ H) × Fin (Module.finrank ℂ H))
    (hp:transportVolumeArg A B C R S T p∉transportBox eps):
    transportVolumeCoeff A B C V U Z x y z D p=0:=by
  classical
  have hAx:1-eps≤gramEigenvalues A p.2.2/R ∧ gramEigenvalues A p.2.2/R≤1+eps ∨
    transportComponent A x p.2.2=0:=or_iff_not_imp_left.mpr (transportComponent_of_outside A x R eps hx _)
  have hBy:1-eps≤gramEigenvalues B p.2.1/S ∧ gramEigenvalues B p.2.1/S≤1+eps ∨
    transportComponent B y p.2.1=0:=or_iff_not_imp_left.mpr (transportComponent_of_outside B y S eps hy _)
  have hCz:1-eps≤gramEigenvalues C p.1/T ∧ gramEigenvalues C p.1/T≤1+eps ∨
    transportComponent C z p.1=0:=or_iff_not_imp_left.mpr (transportComponent_of_outside C z T eps hz _)
  rcases hAx with ha|ha
  · rcases hBy with hb|hb
    · rcases hCz with hc|hc
      · exfalso
        apply hp
        exact ⟨transport_log_difference _ _ eps he he1 ha.1 ha.2 hc.1 hc.2,
          transport_log_difference _ _ eps he he1 hb.1 hb.2 hc.1 hc.2⟩
      · simp [transportVolumeCoeff,hc,transport_fullVolume_wedge,wedgeFock_zero_right]
    · simp [transportVolumeCoeff,hb,transport_fullVolume_wedge,wedgeFock_zero_right,wedgeFock_zero_left]
  · simp [transportVolumeCoeff,ha,transport_fullVolume_wedge,wedgeFock_zero_left]

theorem transportVolumeSymbol_cost_bound (A B C V U Z:EndOp H) (x y z:H)
    (R S T D eps:ℝ) (he:0≤eps) (he1:eps≤1/2)
    (hx:pairCentralProj A R eps x=x) (hy:pairCentralProj B S eps y=y) (hz:pairCentralProj C T eps z=z)
    (f:ℝ × ℝ→ℂ) (M:ℝ) (hf:TransportFourierCost (transportBox eps) f M)
    (ρ:ℝ) (hρ:0≤ρ) (h:∀ u,‖transportVolumeSymbol A B C V U Z x y z R S T D (transportCharacter u)‖≤ρ):
    ‖transportVolumeSymbol A B C V U Z x y z R S T D f‖≤ρ*M:=by
  simp only [transportVolumeSymbol_asFunctional] at h ⊢
  exact transportCost_supported _ (transportBox_zero eps he) f M hf _ _
    (fun i hi=>transportVolumeCoeff_outside_box A B C V U Z x y z R S T D eps he he1 hx hy hz i hi) ρ hρ h

theorem transportVolumeSymbol_cost_difference (A B C V U Z V' U' Z':EndOp H) (x y z:H)
    (R S T D D' eps:ℝ) (he:0≤eps) (he1:eps≤1/2)
    (hx:pairCentralProj A R eps x=x) (hy:pairCentralProj B S eps y=y) (hz:pairCentralProj C T eps z=z)
    (a f:ℝ × ℝ→ℂ) (M:ℝ) (hf:TransportFourierCost (transportBox eps) f M)
    (ρ:ℝ) (hρ:0≤ρ) (h:∀ u,
      ‖transportVolumeSymbol A B C V' U' Z' x y z R S T D' (transportCharacter u)-
        transportVolumeSymbol A B C V U Z x y z R S T D (fun p=>a p*transportCharacter u p)‖≤ρ):
    ‖transportVolumeSymbol A B C V' U' Z' x y z R S T D' f-
      transportVolumeSymbol A B C V U Z x y z R S T D (fun p=>a p*f p)‖≤ρ*M:=by
  let coeff:=fun p=>transportVolumeCoeff A B C V' U' Z' x y z D' p-
    transportVolumeCoeff A B C V U Z x y z D p*a (transportVolumeArg A B C R S T p)
  have eq (F:ℝ × ℝ→ℂ):transportFunctional coeff (transportVolumeArg A B C R S T) F=
      transportVolumeSymbol A B C V' U' Z' x y z R S T D' F-
      transportVolumeSymbol A B C V U Z x y z R S T D (fun p=>a p*F p):=by
    simp only [transportVolumeSymbol_asFunctional,transportFunctional,coeff,sub_mul,Finset.sum_sub_distrib,mul_assoc]
  rw [←eq]
  refine transportCost_supported _ (transportBox_zero eps he) _ _ hf coeff _ ?_ ρ hρ ?_
  · intro p hp
    unfold coeff
    rw [transportVolumeCoeff_outside_box A B C V' U' Z' x y z R S T D' eps he he1 hx hy hz p hp,
      transportVolumeCoeff_outside_box A B C V U Z x y z R S T D eps he he1 hx hy hz p hp]
    simp
  · intro u
    rw [eq]
    exact h u
end
end YangEvenCuts
