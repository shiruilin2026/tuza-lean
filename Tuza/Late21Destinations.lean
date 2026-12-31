import Tuza.Late21Solo
import Tuza.Short19Residual

/-! # The growing triples still present in the §19 residual

The fourth-contact case is already a four-contact pattern. For the
fifth-contact case obtain both other singles from the two-book exchanges.
If both recipients are scarce, their two actual contacts are registered.
Otherwise retain a specified non-scarce recipient in the residual. -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open Tuza.Requests (act buy mem_buy Gpayment Gsecond twoRed)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g r t k l p q : Sym2 V}
    {a x y u v w z : V} {K : C.BlockKit} {b : Bool} {c : V → Bool} {σ : C.B → Fin 3}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


structure G21Site (C : ColorPlan G F) (S : Edges V) where
  a : V
  x : V
  y : V
  u : V
  v : V
  shape : S = tri a x y
  data : C.Growing21 a x y u v
  extra : (C.baseTriangles s(x,y)).Nonempty
  first : C.scarceSites
  left : C.PriorityJoin S first.val s(a,x) s(x,u) s(a,u)
  second : C.scarceSites
  right : C.PriorityJoin S second.val s(a,y) s(y,u) s(a,u)

include h in
/-- The two short targets are actual singles. This disjunction pinpoints
the next unpaid short edge, without any assumption on its owner. -/
theorem TripleOne.destinations (A : C.TripleOne S e f g r t) (J : C.BaseKey f t)
    (he : (C.baseTriangles e).Nonempty) :
    Nonempty (C.G21Site S) ∨
    ∃ T p, T ∉ C.scarceSites ∧ (C.PriorityJoin S T f p r ∨ C.PriorityJoin S T g p r) := by
  obtain ⟨a,x,y,rfl,rfl,rfl,rfl⟩ := A.coordinates h.feasible
  obtain ⟨u,rfl,_⟩ := A.paired_red h.feasible
  obtain ⟨v,rfl,H⟩ := A.long_join h.feasible J
  let W : C.Growing21 a x y u v := ⟨A,J,H⟩
  obtain ⟨Q,hQ⟩ := he
  obtain ⟨T,hT⟩ := W.first_request h hQ
  obtain ⟨U,hU⟩ := W.second_request h
  by_cases ht : T ∈ C.scarceSites
  case neg => exact .inr ⟨T,_,ht,.inl hT⟩
  by_cases hu : U ∈ C.scarceSites
  case neg => exact .inr ⟨U,_,hu,.inr hU⟩
  exact .inl ⟨a,x,y,u,v,rfl,W,⟨Q,hQ⟩,⟨T,ht⟩,hT,⟨U,hu⟩,hU⟩

namespace G21Site
variable (A : C.G21Site S)

def request : Bool → C.Short19Request
  | false => ⟨S,A.first,_,_,_,A.left⟩
  | true => ⟨S,A.second,_,_,_,A.right⟩

def contacts : Finset (Edges V) := {(A.request false).contact,(A.request true).contact}

include h

include A in
theorem outside : S ∉ C.scarceSites := by
  rw [A.shape]
  exact (LatePair.grows A.data).outside h

include hi in
theorem local_payment : LatePair.Solo C S A.contacts (115/2) 1 := by
  obtain ⟨T,ht⟩ := A.extra
  exact Eq.mpr (congrArg (fun T => LatePair.Solo C T A.contacts (115/2) 1) A.shape)
    (A.data.with_second h hi ht)

variable {E : Finset (Edges V)} (P : ∀ i : E, C.G21Site i.val)

include P in
theorem disjoint : Disjoint E C.scarceSites :=
  disjoint_left.mpr fun S hS => (P ⟨S,hS⟩).outside h

include hi P in
theorem submit :
    ∃ U, LatePair.RequestAccount C E U (115/2 * E.card) E.card ∧
      ∀ T ∈ U, ∃ i : E, ∃ b, ((P i).request b).contact = T := by
  let Z (S : Edges V) := if hs : S ∈ E then (P ⟨S,hs⟩).contacts else ∅
  have hh := LatePair.Solo.pool (C := C) (E := E) Z (fun _ => 115/2) (fun _ => 1)
    (fun S hs => by rw [show Z S = _ from dite_eq_left hs]; exact (P ⟨S,hs⟩).local_payment h hi)
  refine ⟨E.biUnion Z,?_,?_⟩
  · simpa [mul_comm] using hh
  intro T hT
  obtain ⟨S,hs,ht⟩ := mem_biUnion.mp hT
  rw [show Z S = _ from dite_eq_left hs,contacts,mem_insert,mem_singleton] at ht
  exact ⟨⟨S,hs⟩,ht.elim (fun he => ⟨false,he.symm⟩) (fun he => ⟨true,he.symm⟩)⟩

end G21Site
end
end Tuza.ColorPlan
