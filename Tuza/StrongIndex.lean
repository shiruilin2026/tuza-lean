import Tuza.RegularOmissions
import Tuza.Settled

/-! # Indexing the three classes of strong singles (§14)

At a nonclosed strong single without an ordinary choice the unused
edge can be omitted for free. At a closed single the saving will come
from the special bases. The remaining sites are exactly the regular ones.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

def strong := univ.filter fun i => ∃ e ∈ X.entry i, C.UnusedChoice e
def simple := X.strong \ X.sites
def closed := X.simple.filter fun i => X.entry i ∈ C.closedStrong
def freeSites := X.simple \ X.closed

theorem entry_single (i) : {X.entry i} ∈ F := (X.mem _).mpr ⟨i,rfl⟩

theorem regular_strong : X.sites ⊆ X.strong := by
  intro i hi
  let s : X.sites := ⟨i,hi⟩
  exact mem_filter.mpr ⟨mem_univ _,_,(X.site s).mem,(X.site s).unused⟩

theorem simple_count : X.simple.card + X.sites.card = X.strong.card :=
  card_sdiff_add_card_eq_card X.regular_strong

theorem closed_count : X.freeSites.card + X.closed.card = X.simple.card :=
  card_sdiff_add_card_eq_card (filter_subset _ _)

theorem card_closed : X.closed.card ≤ C.closedStrong.card := by
  rw [← card_image_of_injective _ X.entry.injective]
  apply card_le_card
  rintro S hS
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hS
  exact (mem_filter.mp hi).2

def unused (i : X.simple) : Sym2 V :=
  ((mem_filter.mp (mem_sdiff.mp i.property).1).2).choose

theorem unused_data (i : X.simple) : X.unused i ∈ X.entry i ∧ C.UnusedChoice (X.unused i) :=
  ((mem_filter.mp (mem_sdiff.mp i.property).1).2).choose_spec

def freeEdge (i : X.freeSites) := X.unused ⟨i.val,(mem_sdiff.mp i.property).1⟩
def freeOmit := univ.image X.freeEdge

theorem free_data (i : X.freeSites) :
    X.freeEdge i ∈ X.entry i ∧ C.UnusedChoice (X.freeEdge i) :=
  X.unused_data ⟨i.val,(mem_sdiff.mp i.property).1⟩

include h
theorem away {a b} (ha : e ∈ X.entry a) (hb : e ∈ X.entry b) : a = b :=
  X.entry.injective (singleton_injective (h.feasible.owner (X.entry_single a) (X.entry_single b)
    (by simpa using ha : e ∈ support {X.entry a}) (by simpa using hb)))

theorem free_count : X.freeOmit.card = X.freeSites.card := by
  have inj : Function.Injective X.freeEdge := by
    intro i j he
    exact Subtype.ext (X.away h (X.free_data i).1 (he.symm ▸ (X.free_data j).1))
  rw [freeOmit,card_image_of_injective _ inj,card_univ,Fintype.card_coe]

theorem free_disjoint : Disjoint X.omissions X.freeOmit := by
  apply disjoint_left.mpr
  intro e he hf
  obtain ⟨s,_,rfl⟩ := mem_image.mp he
  obtain ⟨i,_,heq⟩ := mem_image.mp hf
  have eq := X.away h (X.free_data i).1 (heq.symm ▸ (X.site s).mem)
  exact (mem_sdiff.mp (mem_sdiff.mp i.property).1).2 (eq.symm ▸ s.property)

theorem open_free (i : X.freeSites) :
    ¬ ∃ P ∈ books (F \ C.B), X.freeEdge i ∈ closings G P := by
  intro hh
  obtain ⟨hi,hn⟩ := mem_sdiff.mp i.property
  apply hn
  exact mem_filter.mpr ⟨hi,(mem_closedStrong_iff h).mpr
    ⟨X.entry_single _,_,(X.free_data i).1,(X.free_data i).2,hh⟩⟩

theorem pays_free : C.PaysChoices X.freeOmit ∅ := by
  constructor
  · intro e he P hp hed
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact False.elim (X.open_free h i ⟨P,hp,hed⟩)
  intro x y d he A B H
  obtain ⟨i,_,heq⟩ := mem_image.mp he
  have hsite : C.RegularSite (X.entry i) (X.freeEdge i) :=
    ⟨X.entry_single _,(X.free_data i).1,(X.free_data i).2,X.open_free h i,
      x,y,d,A,B,heq,H⟩
  exact False.elim ((mem_sdiff.mp (mem_sdiff.mp i.property).1).2 (X.all _ _ hsite))

include hi
theorem strong_selection : C.OmissionSelection (X.omissions ∪ X.freeOmit) := by
  have hh (e) (he : e ∈ X.omissions ∪ X.freeOmit) : C.UnusedChoice e := by
    rcases mem_union.mp he with he|he
    · obtain ⟨s,_,rfl⟩ := mem_image.mp he
      exact (X.site s).unused
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact (X.free_data i).2
  apply LengthSelection.selection h hi
  refine ⟨fun e he => .inl (hh e he),?_⟩
  rintro e he _ _ _ ⟨a,b,x,u,rfl,_,A⟩ _
  exact False.elim (A.lengths.no_unused h hi (by simp [tri] : s(a,b) ∈ tri a b x) (hh _ he))

end
end Tuza.ColorPlan.RegularIndex
