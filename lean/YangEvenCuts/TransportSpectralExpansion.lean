import YangEvenCuts.TransportSpectralSymbol
import YangEvenCuts.TransportFourierRepresentation
import YangEvenCuts.WedgeFockBilinear
import YangEvenCuts.VolumeTransfer
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def transportComponent (A:EndOp E) (x:E) (i:Fin (Module.finrank ℂ E)):E :=
  (gramBasis A).repr x i • gramBasis A i

theorem transportSymbol_sum (A:EndOp E) (f:ℝ→ℂ) (x:E):
    transportSymbol A f x=∑ i,f (gramEigenvalues A i+1) • transportComponent A x i:=by
  conv_lhs => rw [←(gramBasis A).sum_repr (transportSymbol A f x)]
  apply Finset.sum_congr rfl
  intro i _
  rw [transportSymbol_repr,transportComponent,mul_smul]
end

section
variable {d:ℕ}
local notation "H" => Reused.Fk (Fin d)
theorem transport_fullVolume_wedge (x y z:H):fullVolume x y z=wedgeFock (wedgeFock x y) z Finset.univ:=rfl

noncomputable def transportVolumeSymbol (A B C V U Z:EndOp H) (x y z:H)
    (R S T D:ℝ) (f:ℝ × ℝ→ℂ):ℂ:=
  ∑ k,∑ j,∑ i,
    (fullVolume (V (transportComponent A x i)) (U (transportComponent B y j)) (Z (transportComponent C z k)) / (D:ℂ))*
    f (Real.log (gramEigenvalues A i/R)/2-Real.log (gramEigenvalues C k/T)/2,
       Real.log (gramEigenvalues B j/S)/2-Real.log (gramEigenvalues C k/T)/2)

theorem transport_volume_expansion (A B C V U Z:EndOp H) (x y z:H)
    (R S T D:ℝ) (u v:ℝ):
    transportVolumeSymbol A B C V U Z x y z R S T D (transportCharacter (u,v)) =
      fullVolume
        (V (transportSymbol A (fun a=>Complex.exp (Complex.I*(u*(Real.log ((a-1)/R)/2):ℝ))) x))
        (U (transportSymbol B (fun a=>Complex.exp (Complex.I*(v*(Real.log ((a-1)/S)/2):ℝ))) y))
        (Z (transportSymbol C (fun a=>Complex.exp (Complex.I*((-u-v)*(Real.log ((a-1)/T)/2):ℝ))) z))/(D:ℂ):=by
  classical
  rw [transportSymbol_sum,transportSymbol_sum,transportSymbol_sum]
  simp only [map_sum,map_smul,transport_fullVolume_wedge]
  simp only [wedgeFock_sum_left,wedgeFock_sum_right,WithLp.ofLp_sum,Finset.sum_apply]
  simp only [wedgeFock_smul_left,wedgeFock_smul_right,PiLp.smul_apply,smul_eq_mul,Finset.sum_div]
  unfold transportVolumeSymbol
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  simp only [transport_fullVolume_wedge,add_sub_cancel_right,transportCharacter,Prod.fst,Prod.snd]
  rw [show Complex.I * (↑(u * (Real.log (gramEigenvalues A i / R) / 2 - Real.log (gramEigenvalues C k / T) / 2) +
      v * (Real.log (gramEigenvalues B j / S) / 2 - Real.log (gramEigenvalues C k / T) / 2)):ℂ)=
    Complex.I * (↑(u * (Real.log (gramEigenvalues A i / R) / 2)):ℂ)+
    Complex.I * (↑(v * (Real.log (gramEigenvalues B j / S) / 2)):ℂ)+
    Complex.I * (↑((-u-v) * (Real.log (gramEigenvalues C k / T) / 2)):ℂ) by push_cast; ring,
    Complex.exp_add,Complex.exp_add]
  ring
end
end YangEvenCuts
