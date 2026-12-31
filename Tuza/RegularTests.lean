import Tuza.RegularRisk

/-! # Finite regular priority and request tests

The two sets of requests are fixed given the enabled sites, before
sampling priorities, block matchings or vertex colors. Shared requests
and repetitions of a priority test can only help.
-/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Credits.Priority (earlier)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {e f r : Sym2 V} {S T : Finset (Sym2 V)}

structure Requests (C : ColorPlan G F) (e : Sym2 V) where
  both : Finset (Sym2 V)
  heads : Finset (Sym2 V)
  bothTests : C.SingleTests e both
  headsTests : C.SingleTests e heads

namespace Requests

def none (C : ColorPlan G F) (e : Sym2 V) : C.Requests e :=
  ⟨∅,∅,⟨by simp [Tests],by simp⟩,⟨by simp [Tests],by simp⟩⟩

theorem of_contacts (h : IsFeasible (triangles G) F) {A : Finset (Sym2 V)}
    (ht : ∀ f ∈ A, ∃ T r, C.CommonContact S T e f r) : C.SingleTests e A := by
  constructor
  · intro f hf
    obtain ⟨_,_,H⟩ := ht f hf
    exact ⟨C.single_edge_blue h H.second H.right,_,H.red,H.triad⟩
  intro f hf
  obtain ⟨_,_,H⟩ := ht f hf
  exact ⟨_,H.second,H.right⟩

variable (Q : C.Requests e)

def active (coin : Bool) := if coin then Q.both ∪ Q.heads else Q.both

theorem tests (coin : Bool) : C.SingleTests e (Q.active coin) := by
  cases coin
  · exact Q.bothTests
  exact Q.bothTests.union Q.headsTests

theorem card (coin : Bool) :
    (Q.active coin).card ≤ Q.both.card + (if coin then Q.heads.card else 0) := by
  cases coin
  · simp [active]
  exact card_union_le _ _

def fee : ℚ := 9 * Q.both.card + 4 * Q.heads.card
end Requests

namespace RegularIndex
variable (X : C.RegularIndex) (s : X.sites) (e : Sym2 V) (w : X.sites → Bool)

abbrev Orders := (w : X.sites → Bool) → (s : X.sites) → (e : Sym2 V) → C.Requests e

def opposing : Finset (Sym2 V) :=
  univ.filter fun f => ∃ t : X.sites, w t = true ∧
    ∃ r, C.CommonContact (X.single s) (X.single t) e f r

theorem mem_opposing : f ∈ X.opposing s e w ↔
    ∃ t : X.sites, w t = true ∧ ∃ r, C.CommonContact (X.single s) (X.single t) e f r := by
  simp [opposing]

theorem opposing_tests (h : IsFeasible (triangles G) F) :
    C.SingleTests e (X.opposing s e w) := by
  apply Requests.of_contacts (S := X.single s) h
  intro f hf
  obtain ⟨_,_,_,A⟩ := (X.mem_opposing s e w).mp hf
  exact ⟨_,_,A⟩

theorem off_opposing (h : IsFeasible (triangles G) F) : e ∉ X.opposing s e w := by
  intro he
  obtain ⟨_,_,_,A⟩ := (X.mem_opposing s e w).mp he
  exact disjoint_left.mp (A.separate h) A.left A.right

theorem opposing_card (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) :
    (X.opposing s e w).card = X.degree s e w := by
  obtain ⟨R,L⟩ := (X.site s).exists_regular h hi
  let A := (X.through s e).filter fun t => w t
  have ht (t) (ht : t ∈ A) := X.mem_through.mp (mem_filter.mp ht).1
  choose f r H using ht
  symm
  refine card_bij f (fun t ht => (X.mem_opposing s e w).mpr
    ⟨t,(mem_filter.mp ht).2,r t ht,H t ht⟩) ?_ ?_
  · intro t ht u hu he
    apply X.single_inj
    have hm : f t ht ∈ X.single u := he.symm ▸ (H u hu).right
    exact singleton_injective (h.feasible.owner (H t ht).second (H u hu).second
      (by simpa using (H t ht).right : f t ht ∈ support {X.single t}) (by simpa using hm))
  intro a ha
  obtain ⟨t,hw,b,B⟩ := (X.mem_opposing s e w).mp ha
  have hu : t ∈ A := mem_filter.mpr ⟨X.mem_through.mpr ⟨_,_,B⟩,hw⟩
  exact ⟨t,hu,((H t hu).unique h L B).2.1⟩

variable (Q : C.Requests e) (π : Equiv.Perm (Sym2 V)) (coin : Bool)

def tests := earlier π e (X.opposing s e w) ∪ Q.active coin

theorem tests_ok (h : IsFeasible (triangles G) F) :
    C.SingleTests e (X.tests s e w Q π coin) :=
  ((X.opposing_tests s e w h).sub (filter_subset _ _)).union (Q.tests coin)

theorem tests_card :
    (X.tests s e w Q π coin).card ≤ (earlier π e (X.opposing s e w)).card +
       (Q.both.card + if coin then Q.heads.card else 0) :=
  (card_union_le _ _).trans (Nat.add_le_add_left (Q.card coin) _)

end RegularIndex
end
end Tuza.ColorPlan
