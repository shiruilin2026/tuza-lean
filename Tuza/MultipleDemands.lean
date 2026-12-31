import Tuza.MultipleOrder

/-! # The actual incoming orders on one or both long demands (§16) -/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open FullCut
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
  {U : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}


namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}

variable (M : Contract C)

def askedBasics (_X : C.RegularIndex) (M : Contract C) (i : Fin (singleCount F)) (f : Sym2 V) : Finset (Edges V) :=
  (C.basicTriangles f).filter (fun T => ∃ w s c, M i w s true c T)

def holdsOthers (i : Fin (singleCount F)) (f : Sym2 V) : Prop :=
  ∀ T ∈ C.basicTriangles f, T ∉ X.askedBasics M i f →
    X.ToRegular i T ∨ X.SponsoredHead D M T

def orderedPrice (i : Fin (singleCount F)) (f : Sym2 V) : ℝ :=
  if (X.askedBasics M i f).Nonempty then 39/4 else 0

def LinkedOrders (_X : C.RegularIndex) (M : Contract C) (i : Fin (singleCount F)) (f g : Sym2 V) : Prop :=
  ∀ w s b c T, M i w s b c T → b = true ∧ T ∈ C.basicDuo f g

theorem linked_order_left (hm : X.LinkedOrders M i f g)
    (hn : ¬ (X.askedBasics M i g).Nonempty) :
    ∀ w s b c T, M i w s b c T → b = true ∧ T ∈ C.basicTriangles f := by
  intro w s b c T hT
  obtain ⟨rfl,ht⟩ := hm w s b c T hT
  exact ⟨rfl,(mem_union.mp ht).resolve_right fun hg =>
    hn ⟨T,mem_filter.mpr ⟨hg,w,s,c,hT⟩⟩⟩

theorem linked_order_swap (hm : X.LinkedOrders M i f g) : X.LinkedOrders M i g f := by
  intro w s b c T hT
  obtain ⟨rfl,ht⟩ := hm w s b c T hT
  exact ⟨rfl,mem_union.mpr (mem_union.mp ht).symm⟩

include h in
theorem basic_paid (he : f ∈ X.entry i) (ht : T ∈ C.basicTriangles f)
    {Y : Edges V} (hd : C.outerCovered f c Y) (hu : ¬ K.secured true σ c T) : ¬Disjoint T Y := by
  obtain ⟨ht,p,hp,r,ho,rfl⟩ := C.mem_basicTriangles.mp ht
  have hb := C.nonbase_blue hp
  exact hd _ hb _ ho ht (BlockKit.unpaid_act hu
    (C.single_edge_blue h.feasible (X.entry_single i) he) hb)

include h in
theorem outer_paid (I : C.Incidence S T e k) {Y : Edges V}
    (hd : C.outerCovered e c Y) (hu : ¬ K.secured true σ c T) : ¬Disjoint T Y := by
  obtain ⟨ht,_,_,he,p,hp,r,hr,_,rfl⟩ := I
  have ha := BlockKit.unpaid_act hu he hp
  have ho := hr.resolve_right fun hm => hu ⟨_,by simp,.inr
    (K.paid_head h.feasible σ hm (Tuza.Requests.red_same ht c ha))⟩
  exact hd p hp r ho ht ha

include h hinj in
theorem linked_received (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅) (hb : (C.baseTriangles s(u,x)).card = 2)
    (hx : 2 ≤ (C.exteriorBases s(v,x)).card) (hm : X.LinkedOrders M i s(v,x) s(u,x)) :
    X.ContractClaim K P D L M i (86 + 39/4 + 39/4) := by
  obtain ⟨Z,hh,hq⟩ := A.both_requested h hinj hb hx
  refine X.contract_home K P D L M he (TicketSite.nil C (X.entry_single i))
    (fun j => (notMem_empty _ j.property).elim) Z (A.two_home h hg K hb)
    (X.empty_bill K P D L i) ?_ ?_ ?_
  · intro w s b c T hT σ hu
    obtain ⟨rfl,ht⟩ := hm w s b c T hT
    refine ⟨rfl,?_⟩
    rcases mem_union.mp ht with ht|ht
    · exact X.basic_paid h K (i := i) (by rw [he]; exact (A.arms h).1) ht (hh c).2 hu
    exact X.basic_paid h K (i := i) (by rw [he]; exact (A.arms h).2.1) ht (hh c).1 hu
  · intro σ c T e k I hd hu ha
    have ho : C.outerCovered e c (Z c) := (MultipleLengths.where_paid hg I).elim
      (fun he => he.symm ▸ (hh c).1) (fun he => he.symm ▸ (hh c).2)
    exact (outer_paid h K I ho hu ha).elim
  rw [TicketSite.nil_fee]
  have hp := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at hp ⊢
  linarith only [hp]

end RegularIndex
end
end Tuza.ColorPlan
