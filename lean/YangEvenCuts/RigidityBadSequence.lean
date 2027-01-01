import YangEvenCuts.RigidityPairedFinish
import YangEvenCuts.RigidityStringPartners
import YangEvenCuts.RigidityComparableLimit
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
open Filter Topology
set_option maxHeartbeats 900000

structure RigidityBadDatum (r s t:ℕ) (η:ℝ) where
  X : PlaneFock (r+s+t)
  Y : PlaneFock (r+s+t)
  Z : PlaneFock (r+s+t)
  w : Fin (r+s+t)→ℝ
  ξ : ℂ
  hx : sectorGradeSupport r X
  hy : sectorGradeSupport s Y
  hz : sectorGradeSupport t Z
  hx1 : ‖X‖=1
  hy1 : ‖Y‖=1
  hz1 : ‖Z‖=1
  hvol : ‖fullVolume X Y Z‖=maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t)
  hw : ∀ i,0≤w i
  hws : ∑ i,w i=1
  hξ : ‖ξ‖=1
  hdev : (r:ℝ)^2*subsetDeviation Finset.univ (1/((r+s+t:ℕ):ℝ)) w≤η
  hclose : ‖X-ξ • subsetQ w r‖≤η
  hOff : ‖rigidityOff X‖≤η
  hOff0 : rigidityOff X≠0
  htan : ∀ u:Form (2*(r+s+t)) 2,Inner.inner ℂ
    (wedgeFock (subsetPowerF (inversePairForm (fun i=>Real.sqrt (w i))) (r-1)) (gradeEmbed u)) (rigidityOff X)=0
  hρ : transportRho r s t≤2

def RigidityAllMax (C₀:ℝ):Prop:=
    ∃ N:ℕ,1≤N ∧ ∀ r s t:ℕ,N≤r → r≤s → s≤t → (s:ℝ)≤C₀*(r:ℝ)^2 →
      ∀ (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s)) (z:HilbertForm (2*(r+s+t)) (2*t)),
      ‖x‖=1 → ‖y‖=1 → ‖z‖=1 →
      volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=(maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):ℂ) →
      ∃ e:Frame (2*(r+s+t)),rigidityOff (frameExteriorMap (inverseModeFrame e) (gradeEmbed (WithLp.ofLp x)))=0

theorem rigidity_bad_sequence (C₀:ℝ) (hC₀:0<C₀) (H:¬RigidityAllMax C₀):
    ∃ r s t:ℕ→ℕ, (∀ i,i+2≤r i∧r i≤s i∧s i≤t i) ∧
      Nonempty ((i:ℕ)→RigidityBadDatum (r i) (s i) (t i) (1/((i:ℝ)+1))) :=by
  classical
  obtain ⟨M,hM,hρ⟩:=transport_nearmax_eventual C₀ hC₀
  have Hbad (i:ℕ):∃ r s t:ℕ,i+2≤r∧r≤s∧s≤t∧Nonempty (RigidityBadDatum r s t (1/((i:ℝ)+1))) :=by
    let η:ℝ:=1/((i:ℝ)+1)
    obtain ⟨N,hN,hcoord⟩:=rigidity_all_coordinate C₀ η hC₀ (by unfold η; positivity)
    let B:=N+M+i+2
    have hbad:¬∀ r s t:ℕ,B≤r → r≤s → s≤t → (s:ℝ)≤C₀*(r:ℝ)^2 →
      ∀ (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s)) (z:HilbertForm (2*(r+s+t)) (2*t)),
      ‖x‖=1 → ‖y‖=1 → ‖z‖=1 →
      volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=(maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):ℂ) →
      ∃ e:Frame (2*(r+s+t)),rigidityOff (frameExteriorMap (inverseModeFrame e) (gradeEmbed (WithLp.ofLp x)))=0 :=by
      intro h; exact H ⟨B,by unfold B; omega,h⟩
    push Not at hbad
    obtain ⟨r,s,t,hr,hrs,hst,hC,x,y,z,hx,hy,hz,hvol,hbad⟩:=hbad
    obtain ⟨e,w,ξ,hdata⟩:=hcoord r s t (by unfold B at hr; omega) hrs hst hC x y z hx hy hz hvol
    dsimp only at hdata
    obtain ⟨hw,hws,hξ,hdev,hXg,hYg,hZg,hX,hY,hZ,hV,hclose,hPclose,hOff,htan⟩:=hdata
    have Hr:transportRho r s t≤2:=(transportRho_le_max r s t (transportK r) (by unfold transportK; positivity)).trans
      (hρ r s t (by unfold B at hr; omega) hrs hst hC (by unfold transportK; positivity))
    refine ⟨r,s,t,by unfold B at hr; omega,hrs,hst,⟨?_⟩⟩
    exact ⟨_,_,_,w,ξ,hXg,hYg,hZg,hX,hY,hZ,hV,hw,hws,hξ,hdev,hclose,hOff,hbad e,htan,Hr⟩
  choose r s t hr hrs hst hd using Hbad
  exact ⟨r,s,t,fun i=>⟨hr i,hrs i,hst i⟩,⟨fun i=>Classical.choice (hd i)⟩⟩

end YangEvenCuts
