import Tuza.ExtendedBook

/-! # Consequences for graphs with restricted four-cliques -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {d p q l m a : Sym2 V}


include h hi

theorem opposite_book (A : X.OppositeResidual i) : ∃ f d, ExtendedBook G f d := by
  obtain ⟨_,_,_,j,_,_,⟨_,_,⟨_,P,R,hP,_⟩,_⟩,_⟩ := A
  obtain ⟨o,_,hc,f,q,d,H⟩ := (C.structured h hi).2 _ (X.entry_single j) P R hP
  obtain ⟨u,hu⟩ := card_pos.mp (hc.symm ▸ Nat.zero_lt_two :
    0 < ((univ : Finset (X.entry j)).erase o).card)
  have ha := H.calls u (mem_erase.mp hu).1
  exact ⟨_,_,ha.extended_book h H.single u.property (hP.2 u).1
    (by rw [H.eq]; simp) (by rw [H.eq]; simp)⟩

theorem claim_book (hu : i ∈ X.claimPending) : ∃ f d, ExtendedBook G f d := by
  rcases X.claim_exposed h hi hu with H|⟨e,he,T,hT⟩
  · exact X.opposite_book h hi H
  obtain ⟨ht,f,d,r,hf,_,rfl⟩ := C.mem_baseTriangles.mp (mem_exteriorBases.mp hT).1
  exact ⟨_,_,hf.extended_book h (X.entry_single _) he ht (by simp) (by simp)⟩

end
end Tuza.ColorPlan.RegularIndex

namespace Tuza
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O J : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {e f r : Sym2 V} {T E P : Edges V} {c : V → Bool}


open Components
namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
   (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
   (K : C.BlockKit) {σ : C.B → Fin 3}
include N hb

variable (X : C.RegularIndex) (hi : C.DistinctInputs)
    (hr : C.release.card = (supplement G O).card)
include hm X hi hr



variable [Nonempty V]

theorem no_releases (he : C.release = ∅) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  apply N.no_claim_pending hb hm X hi hr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hu
  exact (X.claim_release N.optimal hi hu).ne_empty he

theorem extended_book_needed (ht :
    49 * packingNumber G < 20 * coveringNumber G + 16 * deficit (triangles G)) :
    ∃ f d, ExtendedBook G f d := by
  have hn : X.claimPending ≠ ∅ := fun he =>
    (not_le.mpr ht) (N.no_claim_pending hb hm X hi hr he)
  obtain ⟨i,hu⟩ := nonempty_iff_ne_empty.mpr hn
  exact X.claim_book N.optimal hi hu

end NormalBlocks

theorem extended_book_of_excess (ht :
    49 * packingNumber G < 20 * coveringNumber G + 16 * deficit (triangles G)) :
    ∃ f d, ExtendedBook G f d := by
  have hn : (triangles G).Nonempty := by
    by_contra hh
    have h0 : IsCover (triangles G) ∅ := fun t h => False.elim (hh ⟨t,h⟩)
    have hc : coveringNumber G ≤ 0 := h0.tau_le
    have h5 := thirteen_fifths_deficit G
    omega
  obtain ⟨t,ht'⟩ := hn
  obtain ⟨v,_⟩ := (mem_triangles G).mp ht'
  let _ : Nonempty V := ⟨v⟩
  obtain ⟨F,h⟩ := exists_optimal (triangles G)
  obtain ⟨O,B,N,_⟩ := h.normalized ⟨v⟩
  obtain ⟨Y⟩ := N.sources
  obtain ⟨C,hb,hm,hr⟩ := N.coloring_for Y ⟨v⟩
  obtain ⟨X⟩ := C.regularIndex N.optimal.feasible
  exact N.extended_book_needed hb hm X (C.distinct_of_sources N.optimal.feasible Y hr)
    ((congrArg card hr).trans (card_image_of_injOn Y.inj)) ht

theorem without_extended_book (hn : ∀ f d, ¬ ExtendedBook G f d) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  by_contra! hh
  obtain ⟨f,d,H⟩ := extended_book_of_excess hh
  exact hn f d H

theorem cliqueFree_forty_nine (hk : G.CliqueFree 4) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  apply without_extended_book
  rintro f d ⟨g,hg,hc,_,hd,_⟩
  obtain ⟨K,hK,hall⟩ := hg.completed hc hd
  exact hk K ⟨fun x hx y hy hxy => hg.block_edge hd (hall x hx y hy hxy),hK⟩

end
end Tuza
