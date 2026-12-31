import Tuza.ReserveKit
import Tuza.RegularProtection
import Tuza.SpecialCut

/-! # Initial purchases and protection of active contacts (§§12, 17)

Heads can release the special bases. Tails retain the original
compulsory edges and use the chosen opposing pairs in inputless
blocks. All later corrections enter through a set of purchases P.
-/
namespace Tuza
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O J : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {e f r : Sym2 V} {T E P : Edges V} {c : V → Bool}

namespace ColorPlan.BlockKit
variable (K : C.BlockKit) {coin : Bool} {σ : C.B → Fin 3}

def initial (K : C.BlockKit) (E : Edges V) (coin : Bool) (σ : C.B → Fin 3)
    (c : V → Bool) : Edges V :=
  if coin then Cut.purchase G (extended G F) (C.compulsory \ E) ∅ ∅ c
  else C.compulsory ∪ Cut.select G c C.blue true ∪ K.buy false σ c

/-- Only contacts without an initial payment need a correction. -/
def protectsAll (K : C.BlockKit) (coin : Bool) (σ : C.B → Fin 3)
    (c : V → Bool) (P : Edges V) : Prop :=
  ∀ T ∈ triangles G, C.Contact T → K.secured coin σ c T ∨ ¬ Disjoint T P

theorem bought_blue (he : e ∈ G.edgeSet) (hb : e ∈ C.blue) (hc : Cut.same c e = true) :
    e ∈ K.initial E coin σ c := by
  cases coin
  · exact mem_union_left _ (mem_union_right _ (paid_mem he hb hc))
  simp only [initial,↓reduceIte]
  exact (Cut.mem_purchase he c).mpr (.inr (.inl
    ⟨mem_union_left _ (occupied_mono sdiff_subset (mem_sdiff.mp hb).1),hc⟩))

theorem bought_block (he : e ∈ G.edgeSet) (hh : e ∈ K.buy coin σ c) :
    e ∈ K.initial E coin σ c := by
  cases coin
  · exact mem_union_right _ hh
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hh
  have hi' : e ∈ Cut.select G c (C.zone i.val) true := by
    simpa [Block.buy,Block.allEdges,K.edges] using hi
  obtain ⟨hi',hc⟩ := mem_filter.mp hi'
  have hz := (Cut.mem_prune.mp hi').1
  rw [zone,ite_eq_left i.property] at hz
  simp only [initial,↓reduceIte]
  exact (Cut.mem_purchase he c).mpr (.inr (.inl ⟨C.block_subset_extended i.property hz,hc⟩))

theorem protected_contact (H : K.protectsAll coin σ c P)
    (ht : T ∈ triangles G) (hp : C.Contact T) :
    ∃ e ∈ T, e ∈ K.initial E coin σ c ∪ P := by
  rcases H _ ht hp with ⟨e,he,hh⟩|hit
  · refine ⟨e,he,mem_union_left _ ?_⟩
    have heG := triangle_subset_edges G ht he
    exact hh.elim (fun h => K.bought_blue heG h.1 h.2) (K.bought_block heG)
  obtain ⟨e,he,hm⟩ := not_disjoint_iff.mp hit
  exact ⟨e,he,mem_union_right _ hm⟩

/-- It suffices to check the contacts at which both blue edges cross
and the red has not been paid in a block. -/
theorem protects_of_active (H : ∀ e ∈ C.blue, ∀ f ∈ C.blue, ∀ r, C.Red r →
    {e,f,r} ∈ triangles G → C.Contact {e,f,r} → Cut.same c e = false →
    Cut.same c f = false → r ∉ K.buy coin σ c → ¬ Disjoint {e,f,r} P) :
    K.protectsAll coin σ c P := by
  intro T ht hc
  obtain ⟨r,hr,hred,e,he,f,hf,heq,_⟩ := id hc
  subst T
  by_cases h₁ : Cut.same c e = true
  · exact .inl ⟨_,by simp,.inl ⟨he,h₁⟩⟩
  by_cases h₂ : Cut.same c f = true
  · exact .inl ⟨_,by simp,.inl ⟨hf,h₂⟩⟩
  by_cases h₃ : r ∈ K.buy coin σ c
  · exact .inl ⟨_,hr,.inr h₃⟩
  exact .inr (H _ he _ hf _ hred ht hc (by simpa using h₁) (by simpa using h₂) h₃)

end ColorPlan.BlockKit
end
end Tuza
