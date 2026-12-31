import Tuza.MultipleReserveTrade

/-! # Unshared long joins force a retained conflict between the opposite lists -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H D : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {P : Finset (Finset (Sym2 V))} {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z q : V} {p : PageGroup (Sym2 V)}


include h hinj in
theorem MergedRequests.reserve_apart (A : C.MergedRequests D P f g r) (hcl : C.Clashes d e) (hord : C.OrdinarySpoke d)
    (hf : C.Calls f d) (hg : C.Calls g e) (hne : f ≠ g) : Apart f g := by
  have hde : d ≠ e := by
    rintro rfl
    exact hne (hf.same_input hg h.feasible hinj)
  by_cases ha : Apart d e
  · intro u hu hu'
    obtain ⟨v,rfl⟩ := mk_from_mem hu
    obtain ⟨w,rfl⟩ := mk_from_mem hu'
    obtain ⟨p,hp,hd,he⟩ := hcl.target
    have hn : p ∉ C.B := fun hpb => hord.no_zone h.feasible hpb hd
    obtain ⟨i,hi,hfi,hdi⟩ := hf.source (Subset.refl _)
    obtain ⟨j,hj,hgj,hej⟩ := hg.source (Subset.refl _)
    have hij : i ≠ j := by
      intro heq
      subst j
      obtain ⟨hi,hic⟩ := mem_filter.mp hi
      exact hde (card_le_one.mp ((h.feasible.valid _ (mem_sdiff.mp hi).1).closings_card hic)
        _ hdi _ hej)
    induction d using Sym2.ind with | h x y =>
    induction e using Sym2.ind with | h z q =>
    rcases zone_cross h.feasible hp hd he ha with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact A.reserve_row h hn hi hj hp hfi hgj hdi hej hd he hij hx hy
    rw [Sym2.eq_swap (a := z) (b := q)] at hej he
    exact A.reserve_row h hn hi hj hp hfi hgj hdi hej hd he hij hx hy
  exact hf.bases_apart hg h.feasible hde ha

variable {k m l a' d' r' : Sym2 V}

namespace PriorityJoin
variable (J : C.PriorityJoin S T f g t)
    (A : C.SideBase S f k a d r) (U : C.SideBase S f k a' d' r')
    (B : C.SideBase T g m b l s)
    (hr : r ∉ extended G F) (hrt : r ≠ t) (hst : s ≠ t)
variable {n : Sym2 V}
include h hinj J A B hr hrt hst

theorem reserve_clash (hsr : s ≠ r) (hba : b ≠ a) : C.Clashes d l :=
  J.flip.retained_clash h hinj B A hr hrt ⟨hst,hsr,hba⟩
    (fun _ hB hd => False.elim ((A.ord_input h J.left).no_zone h.feasible hB hd))

theorem reserve_avoid (hsr : s ≠ r) (hba : b ≠ a) : Apart a b :=
  (J.flip.requests h B.contact A.contact hr hst hrt hsr hba).swap.reserve_apart h hinj
    (J.reserve_clash h hinj A B hr hrt hst hsr hba) (A.ord_input h J.left) A.call B.call hba.symm

include U

theorem reserve_collision (hr' : r' ∉ extended G F) (hr't : r' ≠ t) (hne : r ≠ r') :
    (s = r ∨ b = a) ∨ (s = r' ∨ b = a') := by
  by_contra! hn
  exact Clashes.meet h.feasible (C.calls_free h.feasible B.call)
    (J.reserve_clash h hinj A B hr hrt hst hn.1.1 hn.1.2).flip
    (J.reserve_clash h hinj U B hr' hr't hst hn.2.1 hn.2.2).flip
    (A.apart h hinj U hr hr' hne)

end PriorityJoin
end Tuza.ColorPlan
