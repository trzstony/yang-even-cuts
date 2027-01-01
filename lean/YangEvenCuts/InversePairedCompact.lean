import YangEvenCuts.InverseFrameCompact
import YangEvenCuts.InverseVacuumDense
namespace YangEvenCuts
open Set
open scoped BigOperators
set_option maxHeartbeats 500000
variable {n:ℕ}

def inversePairedSet (n:ℕ):Set (PlaneFock n):=
  {f|∃ (e:Frame (2*n)) (p:Fin n→ℝ) (ζ:ℂ),(∀ i,0 ≤ p i∧p i ≤ 1)∧‖ζ‖=1∧f=inversePairedInFrame e p ζ}

def inversePairedParams (n:ℕ):Set (InverseRawFrame n × ((Fin n → ℝ) × ℂ)):=
  (inverseFrameSet n).prod ({p:Fin n→ℝ|∀ i,p i∈Set.Icc (0:ℝ) 1}.prod {ζ:ℂ|‖ζ‖=1})

theorem inversePairedParams_compact (n:ℕ):IsCompact (inversePairedParams n):=by
  unfold inversePairedParams
  have hS:IsCompact {ζ:ℂ|‖ζ‖=1}:=by
    have he:{ζ:ℂ|‖ζ‖=1}=Metric.sphere (0:ℂ) 1:=by ext ζ; simp [Metric.mem_sphere,dist_zero_right]
    rw [he]; exact isCompact_sphere _ _
  exact (inverseFrameSet_compact n).prod ((isCompact_pi_infinite (fun _ :Fin n=>(isCompact_Icc : IsCompact (Set.Icc (0:ℝ) 1)))).prod hS)

noncomputable def inversePairedMap (a:InverseRawFrame n × ((Fin n → ℝ) × ℂ)):PlaneFock n:=
  a.2.2 • ∑ I:Finset (Fin n),(inversePairedCoeff a.2.1 I:ℂ) • inverseRawFrameWord a.1 (pairCoords I).sort

theorem inversePairedCoeff_continuous (I:Finset (Fin n)):Continuous (fun p:Fin n→ℝ=>inversePairedCoeff p I):=by
  unfold inversePairedCoeff
  apply Continuous.mul
  · apply continuous_finsetProd _
    intro i hi
    exact Real.continuous_sqrt.comp (continuous_apply i)
  · apply continuous_finsetProd _
    intro i hi
    exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_apply i))

theorem inversePairedMap_continuous (n:ℕ):Continuous (inversePairedMap (n:=n)):=by
  unfold inversePairedMap
  apply (continuous_snd.snd).smul
  apply continuous_finsetSum _
  intro I hI
  exact (Complex.continuous_ofReal.comp ((inversePairedCoeff_continuous I).comp continuous_snd.fst)).smul
    ((inverseRawFrameWord_continuous (pairCoords I).sort).comp continuous_fst)

theorem inversePairedMap_eq (e:Frame (2*n)) (p:Fin n→ℝ) (ζ:ℂ):
    inversePairedMap (e.vec,p,ζ)=inversePairedInFrame e p ζ:=by
  unfold inversePairedMap inversePairedInFrame inversePairedProduct
  rw [map_sum]
  simp only [map_smul,frameExteriorMap_delta,inverseRawFrameWord_eq]

theorem inversePairedSet_image (n:ℕ):inversePairedMap '' inversePairedParams n=inversePairedSet n:=by
  ext f
  constructor
  · rintro ⟨⟨v,p,ζ⟩,⟨hv,hp,hζ⟩,rfl⟩
    let e:Frame (2*n):=⟨v,hv⟩
    refine ⟨e,p,ζ,?_,hζ,?_⟩
    · intro i; exact hp i
    · exact inversePairedMap_eq e p ζ
  · rintro ⟨e,p,ζ,hp,hζ,rfl⟩
    exact ⟨(e.vec,p,ζ),⟨e.orthonormal,fun i=>hp i,hζ⟩,inversePairedMap_eq e p ζ⟩

theorem inversePairedSet_compact (n:ℕ):IsCompact (inversePairedSet n):=by
  rw [←inversePairedSet_image]
  exact (inversePairedParams_compact n).image (inversePairedMap_continuous n)

theorem inverseVacuum_paired (f:PlaneFock n) (hf:f∈inverseOrbit (fockDelta ∅)) (hfe:InverseFixedParity 0 f):
    f∈inversePairedSet n:=by
  have hreg:inverseRegularVacuumSet n⊆inversePairedSet n:=by
    intro x hx
    obtain ⟨⟨hx,he⟩,h0⟩:=hx
    rw [←inverseOperatorGroup_image] at hx
    obtain ⟨A,hA,rfl⟩:=hx
    exact inverseVacuum_regular_paired A hA h0
  exact closure_minimal hreg (inversePairedSet_compact n).isClosed (inverseRegularVacuum_dense n ⟨hf,hfe⟩)

end YangEvenCuts
