import Tuza.MultipleSender

/-! # Directions of sending, free cover, and paid receipt at multiple sites (§16) -/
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


structure MultipleRow (i : Fin (singleCount F)) where
  a : V
  b : V
  d : V
  atSite : X.entry i = tri a b d
  sizes : C.MultipleLengths a b d
  vacant : C.fullTriangles s(a,b) = ∅

namespace MultipleRow
variable {X : C.RegularIndex} (A : X.MultipleRow i)

abbrev long : Sym2 V := s(A.b,A.d)
abbrev short : Sym2 V := s(A.a,A.d)
abbrev High : Prop := 3 ≤ (C.exteriorBases A.short).card
abbrev Linked : Prop := 2 ≤ (C.exteriorBases A.long).card
abbrev Low : Prop := ¬A.High ∧ ¬A.Linked

def requests : Finset (Edges V) :=
  if A.Low then C.basicDuo A.long A.short else ∅

def demands : Finset (Edges V) :=
  if A.High then C.basicTriangles A.long else
  if A.Linked then C.basicDuo A.long A.short else ∅

def free : Finset (Edges V) :=
  if A.High then C.basicTriangles A.short else ∅

def localContacts : Finset (Edges V) := C.basicDuo A.long A.short

theorem partition : A.localContacts = (A.requests ∪ A.demands) ∪ A.free := by
  unfold requests demands free Low localContacts basicDuo
  split_ifs <;> simp_all

theorem no_both (hL : A.Low) : A.demands = ∅ ∧ A.free = ∅ := by
  simp [demands,free,hL.1,hL.2]

theorem no_send (hL : ¬A.Low) : A.requests = ∅ := ite_eq_right hL

include h

theorem arms : A.long ∈ X.entry i ∧ A.short ∈ X.entry i ∧ A.short ≠ A.long := by
  rw [A.atSite]
  exact A.sizes.arms h

theorem haveLong (ht : T ∈ C.basicTriangles A.long) : SinglePartner F (X.entry i) T := by
  rw [A.atSite]
  exact A.sizes.partners h ht

theorem sides_disjoint : Disjoint (C.basicTriangles A.long) (C.basicTriangles A.short) := by
  refine disjoint_left.mpr ?_
  intro T ht hu
  obtain ⟨_,_,_,_,_,he⟩ := C.mem_basicTriangles.mp hu
  have hT : A.short ∈ T := by rw [he]; simp
  obtain ⟨ht,p,hp,r,hr,rfl⟩ := C.mem_basicTriangles.mp ht
  rw [mem_insert,mem_insert,mem_singleton] at hT
  obtain ⟨hf,hg,hn⟩ := A.arms h
  have heq : A.short = p := (hT.resolve_left hn).resolve_right
    (ne_of_mem_of_not_mem (mem_union_left _ (IsFeasible.single_sub (X.entry_single i) hg)) hr)
  have J : C.PriorityJoin (X.entry i) (X.entry i) A.long p r :=
    ⟨X.entry_single i,X.entry_single i,hf,heq ▸ hg,hr,ht⟩
  exact disjoint_left.mp (J.separate h.feasible) hf hf

theorem basic_at (ht : T ∈ A.localContacts) :
    ∃ e ∈ X.entry i, T ∈ C.basicTriangles e := by
  obtain ⟨hf,hg,_⟩ := A.arms h
  exact (mem_union.mp ht).elim (fun ht => ⟨_,hf,ht⟩) (fun ht => ⟨_,hg,ht⟩)

theorem long_demand (hL : A.High) : C.MultipleDemand (X.entry i) A.long := by
  obtain ⟨hf,hg,hd⟩ := A.arms h
  refine ⟨A.short,.inr fun t => MultipleHigh.from_count (X.entry_single i) hg hd ?_ (.inl hL)⟩
  intro k hk h1 h2
  rw [A.atSite,book_sides,mem_insert,mem_insert,mem_singleton] at hk
  obtain rfl := hk.resolve_right (fun hh => hh.elim h2 h1)
  exact A.sizes.gap

include hinj in
theorem demand_out (ht : T ∈ A.demands) :
    ∃ f ∈ X.entry i, T ∈ C.basicTriangles f ∧ C.MultipleDemand (X.entry i) f := by
  obtain ⟨hf,hg,hd⟩ := A.arms h
  unfold demands at ht
  split_ifs at ht with hH hL
  · exact ⟨_,hf,ht,A.long_demand h hH⟩
  · have B := A.sizes.double h hinj hL
    rw [←A.atSite] at B
    rcases mem_union.mp ht with ht|ht
    · exact ⟨_,hf,ht,_,.inl B⟩
    exact ⟨_,hg,ht,_,.inl B.flip⟩
  exact (notMem_empty _ ht).elim

end MultipleRow
end RegularIndex
end
end Tuza.ColorPlan
