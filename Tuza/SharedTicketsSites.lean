import Tuza.SharedTicketsAccount

/-! # Pooling nominations made by separate singles -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {S T : Finset (Sym2 V)}
    {a b x y z w : V} {t : Bool} {c : V → Bool}
    (h : IsOptimal (triangles G) F)

namespace Nomination
variable (N : C.Nomination) (hv : IsFeasible (triangles G) F)
include hv

theorem own_demand (hs : {S} ∈ F) {e : Sym2 V} (he : e ∈ S) (ht : e ∈ N.contact) :
    e = N.demand := by
  rw [contact,book_sides,mem_insert,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · obtain ⟨ho,hc⟩ := mem_filter.mp (C.ordinary N.book.property)
    have hh := hv.owner (mem_sdiff.mp ho).1 hs (fixed_subset _ N.fixed)
      (show N.base ∈ support {S} by simpa [base] using he)
    rw [hh] at hc
    simp at hc
  · rfl
  exact (N.use.red.out (mem_union_left _ (IsFeasible.single_sub hs he))).elim

theorem owner (hs : {S} ∈ F) (he : N.demand ∈ S)
    (ht : {T} ∈ F) {e : Sym2 V} (hf : e ∈ T) (hn : e ∈ N.contact) : S = T := by
  obtain rfl := N.own_demand hv ht hf hn
  exact singleton_injective (hv.owner hs ht (show N.demand ∈ support {S} by simpa using he)
    (by simpa using hf))

end Nomination

structure TicketSite (C : ColorPlan G F) (S : Finset (Sym2 V)) where
  single : {S} ∈ F
  contacts : Finset (Finset (Sym2 V))
  request : contacts → C.Nomination
  id : ∀ i, (request i).contact = i.val
  demand : ∀ i, (request i).demand ∈ S
  unique : ∀ i k, (request i).role = .both → (request k).role = .both →
    (request i).demand = (request k).demand → (request i).book = (request k).book

namespace TicketSite
variable {E : Finset (Finset (Sym2 V))} (P : ∀ i : E, C.TicketSite i.val)

abbrev Slots := Σ i : E, (P i).contacts
def row (j : Slots P) : C.Nomination := (P j.1).request j.2

theorem charge :
    ∑ j : Slots P, (row P j).role.rate =
    ∑ i, ∑ j, ((P i).request j).role.rate := Fintype.sum_sigma _

variable (hv : IsFeasible (triangles G) F)
include hv

theorem distinct : Function.Injective (fun j => (row P j).contact) := by
  rintro ⟨i,a⟩ ⟨k,b⟩ he
  change ((P i).request a).contact = ((P k).request b).contact at he
  have hi : i = k := Subtype.ext (((P i).request a).owner hv (P i).single
    ((P i).demand a) (P k).single ((P k).demand b) (he.symm ▸ ((P k).request b).mem_demand))
  subst k
  rw [(P i).id,(P i).id] at he
  obtain rfl := Subtype.ext he
  rfl

theorem separate (j k : Slots P) (hj : (row P j).role = .both)
    (hk : (row P k).role = .both) (he : (row P j).demand = (row P k).demand) :
    (row P j).book = (row P k).book := by
  obtain ⟨i,a⟩ := j
  obtain ⟨u,b⟩ := k
  change ((P i).request a).demand = ((P u).request b).demand at he
  have hi : i = u := Subtype.ext (singleton_injective (hv.owner (P i).single (P u).single
    (show ((P i).request a).demand ∈ support {i.val} by simpa using (P i).demand a)
    (by rw [he]; simpa using (P u).demand b)))
  subst u
  exact (P i).unique a b hj hk he

theorem sheet : ∃ A : C.TicketSheet (Slots P), A.row = row P ∧ A.Separate := by
  obtain ⟨A,ha⟩ := TicketSheet.make hv (row P) (distinct P hv)
  refine ⟨A,ha,?_⟩
  rw [TicketSheet.Separate,ha]
  exact separate P hv

end TicketSite

namespace WeakBatch
variable {K : C.BlockKit} (B : WeakBatch K) (hv : IsFeasible (triangles G) F)
    (N : J → C.Nomination)
omit [Fintype J]
include hv

theorem elsewhere (j : J) (hs : {S} ∈ F) (he : (N j).demand ∈ S) (hn : S ∉ B.sites) :
    (N j).contact ∉ B.lights := by
  intro hh
  obtain ⟨i,_,hT⟩ := mem_biUnion.mp hh
  obtain ⟨e,hf,ht,_⟩ := (B.rule i).light _ hT
  obtain ⟨_,_,_,_,_,_,heq⟩ := C.mem_baseTriangles.mp (mem_exteriorBases.mp ht).1
  exact hn (((N j).owner hv hs he (B.single _ i.property) hf (by rw [heq]; simp)).symm ▸ i.property)

theorem with_lights (hn : Function.Injective (fun j => (N j).contact))
    (ho : ∀ j, (N j).contact ∉ B.lights) :
    ∃ A : C.TicketSheet (J ⊕ B.lights),
      (∀ j, A.row (.inl j) = N j) ∧
      ∀ i : B.lights, (A.row (.inr i)).contact = i.val ∧ (A.row (.inr i)).role = .light := by
  choose L hL hl using fun i : B.lights => (B.light i.property).nominate hv
  have he : Function.Injective (fun j => (Sum.elim N L j).contact) := by
    rintro (j|j) (k|k) h <;> simp only [Sum.elim_inl,Sum.elim_inr,hL] at h
    · exact congrArg Sum.inl (hn h)
    · exact (ho j (h.symm ▸ k.property)).elim
    · exact (ho k (h ▸ j.property)).elim
    exact congrArg Sum.inr (Subtype.ext h)
  obtain ⟨A,hA⟩ := TicketSheet.make hv (Sum.elim N L) he
  exact ⟨A,fun _ => by rw [hA]; rfl,fun i => by rw [hA]; exact ⟨hL i,hl i⟩⟩

theorem with_sites {E : Finset (Finset (Sym2 V))} (P : ∀ i : E, C.TicketSite i.val)
    (hd : Disjoint E B.sites) :
    ∃ A : C.TicketSheet (TicketSite.Slots P ⊕ B.lights), A.Separate ∧
      (∀ j, A.row (.inl j) = TicketSite.row P j) ∧
      ∀ i : B.lights, (A.row (.inr i)).contact = i.val ∧ (A.row (.inr i)).role = .light := by
  obtain ⟨A,hr,hl⟩ := B.with_lights hv (TicketSite.row P) (TicketSite.distinct P hv)
    (fun j => B.elsewhere hv _ j (P j.1).single ((P j.1).demand j.2)
      (disjoint_left.mp hd j.1.property))
  refine ⟨A,?_,hr,hl⟩
  rintro (j|j) (k|k) hj hk he
  · rw [hr] at hj
    rw [hr] at hk
    rw [hr,hr] at he ⊢
    exact TicketSite.separate P hv j k hj hk he
  · simp [(hl k).2] at hk
  · simp [(hl j).2] at hj
  simp [(hl j).2] at hj

end WeakBatch


end
end Tuza.ColorPlan

