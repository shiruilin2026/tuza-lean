import Tuza.ContractSide

/-! # Reading both endpoints of a paired request in the same orientation -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {r u w v z y x a b : V} {e f g k d p q t : Sym2 V} {S T W : Edges V}
    (h : IsOptimal (triangles G) F) (R : C.RequestPair r u w v z)

namespace RequestPair
include R h

theorem locate (U : C.TicketUse b x a) (he : s(b,a) ∈ tri r u v)
    (hk : k ∈ tri r u w) (hl : k ∈ ({s(b,a),s(b,x),s(a,x)} : Edges V)) :
    ∃ y t, C.PairSide r u w v y t s(b,a) s(b,x) := by
  have hw : s(r,w) ∉ tri r u v := by
    have hh : Disjoint (support {tri r u v}) (support {tri r w z}) :=
      h.feasible.disjoint R.first R.second (by simpa using R.ne)
    rw [support_singleton,support_singleton] at hh
    exact fun hm => disjoint_left.mp hh hm (by simp [tri])
  have hv : v ≠ w := fun h => hw (h ▸ tip_edge r u v)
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
    · exact ⟨_,_,.left _ U⟩
    rw [eq_swap (a := b) (b := a)]
    exact ⟨_,_,.right _ U⟩
  have hs : s(a,x) = s(u,w) := by
    have hw' : s(b,a) ≠ s(r,w) := fun hh => hw (hh ▸ he)
    rw [show tri r u w = {s(r,u),s(r,w),s(u,w)} by
      rw [book_sides]] at hk
    simp only [mem_insert,mem_singleton] at hk hl
    grind only
  have hz : b = v ∧ x = w ∧ a = u := by
    simp only [tri,mem_insert,mem_singleton,Ne,Sym2.eq_iff] at he hs H hx
    grind only
  obtain ⟨rfl,rfl,rfl⟩ := hz
  exact ⟨_,_,.shared U⟩

theorem from_light (hl : C.LightEligible (tri r u v) W)
    (hk : k ∈ tri r u w) (hw : k ∈ W) :
    ∃ y t e f, C.PairSide r u w v y t e f ∧
      ∀ (K : C.BlockKit) b σ c, ¬K.secured b σ c W → act e f c := by
  obtain ⟨e,he,hW,_⟩ := hl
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
  obtain ⟨y,t,A⟩ := R.locate h U he hk hw
  exact ⟨y,t,_,_,A,fun K b σ c hn => BlockKit.unpaid_act hn
    (C.single_edge_blue h.feasible R.first he) (H.blue h.feasible)⟩

set_option maxHeartbeats 450000 in
theorem payment_side (hl : C.LightEligible (tri r u v) W)
    (H : C.PayTogether (tri r u w) W k) :
    ∃ y t e f, C.PairSide r u w v y t e f ∧
      C.PaymentPair (tri r u w) W k (joint r u w) (act e f) := by
  obtain ⟨_,_,D⟩ := H
  obtain ⟨y,t,e,f,A,ha⟩ := R.from_light h hl D.left D.right
  refine ⟨y,t,e,f,A,D.distinct,D.left,D.right,
    ⟨R.activation_mass h,A.mass_addition h.feasible,?_⟩,?_⟩
  · have ht := Tuza.Tickets.partition (joint r u w) (fun c => Simultaneous c e f)
    unfold act
    linarith only [ht,R.activation_mass h,R.extra_mass h A]
  intro K b σ c
  refine ⟨?_,ha K b σ c⟩
  intro hn
  rw [book_sides] at hn
  exact BlockKit.unpaid_act hn
    (C.single_edge_blue h.feasible R.first (by simp [tri]))
    (C.single_edge_blue h.feasible R.second (by simp [tri]))

end RequestPair
end
end Tuza.ColorPlan
