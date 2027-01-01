import YangEvenCuts.RigidityPairedFinish
import YangEvenCuts.RigidityStringPartners
import YangEvenCuts.RigidityComparableLimit
import YangEvenCuts.RigidityBadSequence
import YangEvenCuts.V3RigidityCoordinateData
import YangEvenCuts.V3TransportNearMax
namespace YangEvenCuts
open MeasureTheory Filter Topology
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
def v3RigidityAllMax:Prop:=
    ∃ N:ℕ,1≤N ∧ ∀ r s t:ℕ,N≤r → r≤s → s≤t →
      ∀ (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s)) (z:HilbertForm (2*(r+s+t)) (2*t)),
      ‖x‖=1 → ‖y‖=1 → ‖z‖=1 →
      volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=(maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):ℂ) →
      ∃ e:Frame (2*(r+s+t)),rigidityOff (frameExteriorMap (inverseModeFrame e) (gradeEmbed (WithLp.ofLp x)))=0

theorem v3Rigidity_bad_sequence  (H:¬v3RigidityAllMax):
    ∃ r s t:ℕ→ℕ, (∀ i,i+2≤r i∧r i≤s i∧s i≤t i) ∧
      Nonempty ((i:ℕ)→RigidityBadDatum (r i) (s i) (t i) (1/((i:ℝ)+1))) :=by
  classical
  obtain ⟨M,hM,hρ⟩:=v3Transport_nearmax_eventual
  have Hbad (i:ℕ):∃ r s t:ℕ,i+2≤r∧r≤s∧s≤t∧Nonempty (RigidityBadDatum r s t (1/((i:ℝ)+1))) :=by
    let η:ℝ:=1/((i:ℝ)+1)
    obtain ⟨N,hN,hcoord⟩:=v3Rigidity_all_coordinate η (by unfold η; positivity)
    let B:=N+M+i+2
    have hbad:¬∀ r s t:ℕ,B≤r → r≤s → s≤t →
      ∀ (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s)) (z:HilbertForm (2*(r+s+t)) (2*t)),
      ‖x‖=1 → ‖y‖=1 → ‖z‖=1 →
      volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=(maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):ℂ) →
      ∃ e:Frame (2*(r+s+t)),rigidityOff (frameExteriorMap (inverseModeFrame e) (gradeEmbed (WithLp.ofLp x)))=0 :=by
      intro h; exact H ⟨B,by unfold B; omega,h⟩
    push Not at hbad
    obtain ⟨r,s,t,hr,hrs,hst,x,y,z,hx,hy,hz,hvol,hbad⟩:=hbad
    obtain ⟨e,w,ξ,hdata⟩:=hcoord r s t (by unfold B at hr; omega) hrs hst x y z hx hy hz hvol
    dsimp only at hdata
    obtain ⟨hw,hws,hξ,hdev,hXg,hYg,hZg,hX,hY,hZ,hV,hclose,hPclose,hOff,htan⟩:=hdata
    have Hr:transportRho r s t≤2:=(transportRho_le_max r s t (transportK r) (by unfold transportK; positivity)).trans
      (hρ r s t (by unfold B at hr; omega) hrs hst (by unfold transportK; positivity))
    refine ⟨r,s,t,by unfold B at hr; omega,hrs,hst,⟨?_⟩⟩
    exact ⟨_,_,_,w,ξ,hXg,hYg,hZg,hX,hY,hZ,hV,hw,hws,hξ,hdev,hclose,hOff,hbad e,htan,Hr⟩
  choose r s t hr hrs hst hd using Hbad
  exact ⟨r,s,t,fun i=>⟨hr i,hrs i,hst i⟩,⟨fun i=>Classical.choice (hd i)⟩⟩

end YangEvenCuts
