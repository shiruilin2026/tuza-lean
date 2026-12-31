import Tuza.Unified21Route
import Tuza.Late21Boundary

/-! # Graph customers with two recipients in the main correction

The two other singles are obtained from the actual common contacts.
There is no requirement that their classes agree. The growing triple
uses a mixed ticket, while a fan needs just its long crossing. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

structure MainPair21 (X : C.RegularIndex) (S : Edges V) where
  a : V
  x : V
  y : V
  u : V
  shape : S = tri a x y
  first : X.mainGroup
  left : C.PriorityJoin S first.val s(a,x) s(x,u) s(a,u)
  second : X.mainGroup
  right : C.PriorityJoin S second.val s(a,y) s(y,u) s(a,u)

structure MainG21 (X : C.RegularIndex) (S : Edges V) extends X.MainPair21 S where
  v : V
  data : C.Growing21 a x y u v
  extra : (C.baseTriangles s(x,y)).Nonempty

structure MainZ21 (X : C.RegularIndex) (S : Edges V) extends X.MainPair21 S where
  fan : C.ClassZ a x y u

namespace MainPair21
variable (A : X.MainPair21 S)

def request : Bool → C.KRequest19 X.mainGroup
  | false => ⟨S,⟨A.first.val,mem_union_right _ A.first.property⟩,_,_,_,A.left⟩
  | true => ⟨S,⟨A.second.val,mem_union_right _ A.second.property⟩,_,_,_,A.right⟩

def contacts : Finset (Edges V) := {(A.request false).contact,(A.request true).contact}

variable {E : Finset (Edges V)} (P : ∀ i : E, X.MainPair21 i.val)

def orders (j : E × Bool) := (P j.1).request j.2

theorem submit {q : ℝ} (H : ∀ i : E, LatePair.Solo C i.val (P i).contacts q 1) :
    ∃ U, LatePair.RequestAccount C E U (q * E.card) E.card ∧
      ∀ T ∈ U, ∃ j, (orders P j).contact = T := by
  let Z (S : Edges V) := if hs : S ∈ E then (P ⟨S,hs⟩).contacts else ∅
  have hh := LatePair.Solo.pool (C := C) (E := E) Z (fun _ => q) (fun _ => 1)
    (fun S hs => by rw [show Z S = _ from dite_eq_left hs]; exact H ⟨S,hs⟩)
  refine ⟨E.biUnion Z,?_,?_⟩
  · simpa [mul_comm] using hh
  intro T hT
  obtain ⟨S,hs,ht⟩ := mem_biUnion.mp hT
  rw [show Z S = _ from dite_eq_left hs,contacts,mem_insert,mem_singleton] at ht
  exact ht.elim (fun he => ⟨(⟨S,hs⟩,false),he.symm⟩) (fun he => ⟨(⟨S,hs⟩,true),he.symm⟩)

theorem count_external {D : Finset (Edges V)} (hd : D ⊆ E)
    (ho : ∀ i : E, i.val ∈ D → ∃ b, ((P i).request b).dest.val ∉ C.scarceSites) :
    D.card ≤ (MixedReceipts.outside (orders P)).card := by
  have hsub : D ⊆ (MixedReceipts.outside (orders P)).image (fun j => j.1.val) := by
    intro S hs
    let i : E := ⟨S,hd hs⟩
    obtain ⟨b,hb⟩ := ho i hs
    exact mem_image.mpr ⟨(i,b),mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩
  exact (card_le_card hsub).trans card_image_le

end MainPair21

theorem MainG21.local_payment (A : X.MainG21 S) :
    IsOptimal (triangles G) F → C.DistinctInputs →
    LatePair.Solo C S A.contacts (115/2) 1 := by
  intro h hi
  obtain ⟨T,ht⟩ := A.extra
  exact Eq.mpr (congrArg (fun T => LatePair.Solo C T A.contacts (115/2) 1) A.shape)
    (A.data.with_second h hi ht)

theorem MainG21.external (A : X.MainG21 S) (hn : ¬Nonempty (C.G21Site S)) :
    ∃ b, (A.request b).dest.val ∉ C.scarceSites := by
  by_contra! hp
  exact hn ⟨A.a,A.x,A.y,A.u,A.v,A.shape,A.data,A.extra,
    ⟨_,hp false⟩,A.left,⟨_,hp true⟩,A.right⟩

def liftG21 (X : C.RegularIndex) (A : C.G21Site S) : X.MainG21 S :=
  ⟨⟨A.a,A.x,A.y,A.u,A.shape,⟨_,mem_union_right _ (mem_union_left _ A.first.property)⟩,A.left,
    ⟨_,mem_union_right _ (mem_union_left _ A.second.property)⟩,A.right⟩,A.v,A.data,A.extra⟩

include h in
theorem MainZ21.local_payment (A : X.MainZ21 S) :
    LatePair.Solo C S A.contacts 58 1 := by
  let Y : C.MarkBuy := fun _ _ => longCross s(A.x,A.y)
  have hs : {S} ∈ F := A.left.left
  refine ⟨TicketSite.nil C hs,Y,_,fun j => False.elim (notMem_empty _ j.property),
    MarkBound.exact_size (fun _ => ?_),?_,?_⟩
  · exact ((Cut.Reads.same s(A.x,A.y)).by_one
      (fun c => (longCross s(A.x,A.y) c).card)
      (fun c t hh => by simp [longCross,Requests.crossing,hh])).mono (by decide)
  · have he := triangle_subset_edges G ((h.feasible.valid _ A.fan.single).subset
      (mem_singleton_self _)) (show s(A.x,A.y) ∈ tri A.a A.x A.y by simp [tri])
    rw [C.tally_exact,TicketSite.nil_fee]
    unfold Y
    rw [longCross_bill C he]
    norm_num
  intro K b σ c T e k I hn hd
  have I' := I
  rw [A.shape] at I'
  right
  rw [MainPair21.contacts,mem_insert,mem_singleton]
  rcases A.fan.lengths.contact_cases h A.fan.single I' with ⟨_,ht⟩|he|⟨_,ht⟩
  · exact .inl ht
  · have hc : Requests.crossing e c := (I.unpaid hn).1
    subst e
    exact False.elim (disjoint_left.mp hd I.demand_mem (by simp [Y,longCross,hc]))
  exact .inr ht

end
end Tuza.ColorPlan.RegularIndex
