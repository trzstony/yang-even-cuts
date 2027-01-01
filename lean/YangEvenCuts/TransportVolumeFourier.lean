import YangEvenCuts.TransportCharacterBound
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
open MeasureTheory
section
variable {d:ℕ}
local notation "H" => Reused.Fk (Fin d)
local notation "I" => Fin (Module.finrank ℂ H)
local notation "J" => I × I × I

noncomputable def transportVolumeCoeff (A B C V U Z:EndOp H) (x y z:H) (D:ℝ) (p:J):ℂ :=
  fullVolume (V (transportComponent A x p.2.2)) (U (transportComponent B y p.2.1)) (Z (transportComponent C z p.1))/(D:ℂ)

noncomputable def transportVolumeArg (A B C:EndOp H) (R S T:ℝ) (p:J):ℝ × ℝ :=
  (Real.log (gramEigenvalues A p.2.2/R)/2-Real.log (gramEigenvalues C p.1/T)/2,
   Real.log (gramEigenvalues B p.2.1/S)/2-Real.log (gramEigenvalues C p.1/T)/2)

theorem transportVolumeSymbol_asFunctional (A B C V U Z:EndOp H) (x y z:H)
    (R S T D:ℝ) (f:ℝ × ℝ→ℂ):
    transportVolumeSymbol A B C V U Z x y z R S T D f =
      transportFunctional (transportVolumeCoeff A B C V U Z x y z D) (transportVolumeArg A B C R S T) f:=by
  unfold transportVolumeSymbol transportFunctional transportVolumeCoeff transportVolumeArg
  simp only [Fintype.sum_prod_type]

theorem transportVolumeSymbol_add (A B C V U Z:EndOp H) (x y z:H)
    (R S T D:ℝ) (f g:ℝ × ℝ→ℂ):
    transportVolumeSymbol A B C V U Z x y z R S T D (fun p=>f p+g p)=
      transportVolumeSymbol A B C V U Z x y z R S T D f+
      transportVolumeSymbol A B C V U Z x y z R S T D g:=by
  simp only [transportVolumeSymbol_asFunctional,transportFunctional_add]

theorem transportVolumeSymbol_fourier_bound (A B C V U Z:EndOp H) (x y z:H)
    (R S T D:ℝ) (f:ℝ × ℝ→ℂ) (μ:Measure (ℝ × ℝ)) (g:ℝ × ℝ→ℂ) (hg:Integrable g μ)
    (hf:∀ p,f (transportVolumeArg A B C R S T p)=∫ u,g u*transportCharacter u (transportVolumeArg A B C R S T p) ∂μ)
    (ρ:ℝ) (hρ:0≤ρ)
    (h:∀ u,‖transportVolumeSymbol A B C V U Z x y z R S T D (transportCharacter u)‖≤ρ):
    ‖transportVolumeSymbol A B C V U Z x y z R S T D f‖≤ρ*(∫ u,‖g u‖ ∂μ):=by
  simp only [transportVolumeSymbol_asFunctional] at h ⊢
  exact transportFunctional_fourier_bound _ _ _ _ _ hg hf ρ hρ h

theorem transportVolumeSymbol_difference_fourier (A B C V U Z V' U' Z':EndOp H) (x y z:H)
    (R S T D D':ℝ) (a:ℝ × ℝ→ℂ)
    (f:ℝ × ℝ→ℂ) (μ:Measure (ℝ × ℝ)) (g:ℝ × ℝ→ℂ) (hg:Integrable g μ)
    (hf:∀ p,f (transportVolumeArg A B C R S T p)=∫ u,g u*transportCharacter u (transportVolumeArg A B C R S T p) ∂μ)
    (ρ:ℝ) (hρ:0≤ρ) (h:∀ u,
      ‖transportVolumeSymbol A B C V' U' Z' x y z R S T D' (transportCharacter u)-
        transportVolumeSymbol A B C V U Z x y z R S T D (fun p=>a p*transportCharacter u p)‖≤ρ):
    ‖transportVolumeSymbol A B C V' U' Z' x y z R S T D' f-
      transportVolumeSymbol A B C V U Z x y z R S T D (fun p=>a p*f p)‖≤ρ*(∫ u,‖g u‖ ∂μ):=by
  let coeff:=fun p=>transportVolumeCoeff A B C V' U' Z' x y z D' p-
    transportVolumeCoeff A B C V U Z x y z D p*a (transportVolumeArg A B C R S T p)
  have he (F:ℝ × ℝ→ℂ):transportFunctional coeff (transportVolumeArg A B C R S T) F=
      transportVolumeSymbol A B C V' U' Z' x y z R S T D' F-
      transportVolumeSymbol A B C V U Z x y z R S T D (fun p=>a p*F p):=by
    simp only [transportVolumeSymbol_asFunctional,transportFunctional,coeff,sub_mul,Finset.sum_sub_distrib,mul_assoc]
  rw [←he]
  exact transportFunctional_fourier_bound _ _ _ _ _ hg hf ρ hρ (fun u=>by rw [he]; exact h u)
end
end YangEvenCuts
