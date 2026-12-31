import Tuza.Joint18Assembly
import Tuza.PairObservation

/-! # Registering actual base contacts for a paired short request -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut Tuza.Requests
namespace RequestPair
variable {k : Sym2 V} {W : Edges V} (h : IsOptimal (triangles G) F)
    (R : C.RequestPair r u w v z)

include R h
set_option maxHeartbeats 450000 in
theorem nominate (hl : C.LightEligible (tri r u v) W)
    (hk : k ∈ tri r u w) (hw : k ∈ W)
    (sole : ∀ q, C.BasicKey s(r,w) q → q = s(u,w)) :
    ∃ N : C.Nomination, N.PairedAt r u w v ∧ N.contact = W ∧ N.demand ∈ tri r u v := by
  obtain ⟨e,he,hW,hf⟩ := hl
  obtain ⟨hW,p,hp,ho⟩ := mem_exteriorBases.mp hW
  obtain ⟨ht,f,d,q,H,_,rfl⟩ := C.mem_baseTriangles.mp hW
  have ho' : q ∉ extended G F := by
    rw [mem_insert,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact False.elim (ho (mem_union_left _ (IsFeasible.single_sub R.first he)))
    · exact False.elim (ho (mem_union_left _ (in_old_support (mem_sdiff.mp (H.blue h.feasible)).1)))
    exact ho
  obtain ⟨b,a,x,rfl,rfl,rfl,_⟩ := named_contact ht rfl
  have U : C.TicketUse b x a :=
    ⟨⟨d,H⟩,⟨_,R.first,he⟩,TicketOuter.rev
      ⟨triangle_subset_edges G ht (by simp : s(a,x) ∈ _),ho'⟩⟩
  have hcon : tri b x a = {s(b,a),s(b,x),s(a,x)} := by
    rw [book_sides,insert_comm,eq_swap (a := x) (b := a)]
  have hnw : s(r,w) ∉ tri r u v := by
    have hh : Disjoint (support {tri r u v}) (support {tri r w z}) :=
      h.feasible.disjoint R.first R.second (by simpa using R.ne)
    rw [support_singleton,support_singleton] at hh
    exact fun hm => disjoint_left.mp hh hm (by simp [tri])
  have hv : v ≠ w := fun h => hnw (h ▸ tip_edge r u v)
  have hr := (R.demand.adj h.feasible).ne
  have hrw := (R.swap.demand.adj h.feasible).ne
  have hu := R.red.adj.ne
  have hx : s(b,x) ≠ s(r,w) := by
    intro hh
    exact U.base.no_single h.feasible ⟨_,R.second,by rw [hh];simp [tri]⟩
  have h₁ : s(b,x) ≠ s(r,u) := fun hh =>
    U.base.no_single h.feasible ⟨_,R.first,by rw [hh];simp [tri]⟩
  have h₂ : s(b,x) ≠ s(u,w) := fun hh =>
    R.red.out (hh ▸ mem_union_left _ (in_old_support (mem_sdiff.mp (U.base.blue h.feasible)).1) : s(u,w) ∈ extended G F)
  have h₃ : s(a,x) ≠ s(r,w) := fun hh =>
    U.red.rev.out (mem_union_left _ (IsFeasible.single_sub R.second (by rw [hh];simp [tri])))
  have h₄ : s(a,x) ≠ s(r,u) := fun hh =>
    U.red.rev.out (mem_union_left _ (IsFeasible.single_sub R.first (by rw [hh];simp [tri])))
  have ha : s(b,a) ≠ s(u,w) := fun hh =>
    R.red.out (mem_union_left _ (IsFeasible.single_sub R.first (hh ▸ he)))
  by_cases H : s(b,a) = s(r,u)
  · rcases Sym2.eq_iff.mp H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have P : C.Individual b x a w true := ⟨U,.first R.swap.demand R.red⟩
      exact ⟨Nomination.pair P hf,⟨rfl,rfl,.inl ⟨rfl,rfl,rfl,rfl⟩⟩,hcon,he⟩
    have P : C.Individual b x a w false := ⟨U,.second R.swap.demand R.red sole⟩
    exact ⟨Nomination.pair P hf,⟨rfl,rfl,.inr (.inl ⟨rfl,rfl,rfl,rfl⟩)⟩,hcon,he⟩
  have hs : s(a,x) = s(u,w) := by
    have hnw' : s(b,a) ≠ s(r,w) := fun hh => hnw (hh ▸ he)
    rw [show tri r u w = {s(r,u),s(r,w),s(u,w)} by
      rw [book_sides]] at hk
    simp only [mem_insert,mem_singleton] at hk hw
    grind only
  have hz : b = v ∧ x = w ∧ a = u := by
    simp only [tri,mem_insert,mem_singleton,Ne,Sym2.eq_iff] at he hs H hx
    grind only
  obtain ⟨rfl,rfl,rfl⟩ := hz
  have P : C.Individual b x a r false := ⟨U,.shared R.tip.rev R.demand.rev R.swap.demand.rev⟩
  exact ⟨Nomination.pair P hf,⟨rfl,rfl,.inr (.inr ⟨rfl,rfl,rfl,rfl,rfl⟩)⟩,hcon,he⟩

end RequestPair

end
end Tuza.ColorPlan

