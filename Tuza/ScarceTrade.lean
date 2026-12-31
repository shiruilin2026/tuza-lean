import Tuza.ScarceRedPair

/-! # Accounting for a common block in the marked exchange -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable {H D : GroupFamily (Sym2 V)} {P : Finset (Finset (Sym2 V))}

def OneTarget (C : ColorPlan G F) (d e : Sym2 V) :=
  ∃ i ∈ books (F \ C.B), d ∈ support i ∧ e ∈ support i

include h hi in
theorem RedPair.trade (L : C.RedPair D P a b r s t) (A : C.Calls a d) (B : C.Calls b e)
    (hd : C.OrdinarySpoke d) (he : C.OrdinarySpoke e) (hab : a ≠ b)
    (hn : ¬ C.Clashes d e) :
    ¬ C.Separate r s ∧ (C.OneTarget d e → Apart r s) := by
  have hde : d ≠ e := by rintro rfl; exact hab (A.same_input B h.feasible hi)
  obtain ⟨i,hi,hai,hdi⟩ := A.source (show F \ C.B ⊆ F \ C.B from Subset.rfl)
  obtain ⟨j,hj,hbj,hej⟩ := B.source (show F \ C.B ⊆ F \ C.B from Subset.rfl)
  have hij : i ≠ j := by
    rintro rfl
    exact hde (card_le_one.mp
      ((h.feasible.valid _ (mem_sdiff.mp (mem_filter.mp hi).1).1).closings_card
      (mem_filter.mp hi).2) _ hdi _ hej)
  have hbooks (H : GroupFamily (Sym2 V)) (hsub : F \ C.B ⊆ H) :
      i ∈ books H ∧ j ∈ books H :=
    ⟨mem_filter.mpr ⟨hsub (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩,
      mem_filter.mpr ⟨hsub (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩⟩
  have hout {H : GroupFamily (Sym2 V)} (hr : r ∉ occupied H) (ht : t ∉ occupied H)
      (x) (hx : x ∈ P.biUnion id) (hX : x ∈ occupied H) :
      x ∈ occupied D ∨ x ∈ fixedEdges i ∨ x ∈ fixedEdges j ∨ x = s := by
    rcases L.bound _ hx with h|rfl|rfl|rfl|rfl|rfl
    · exact .inl h
    · exact .inr (.inl hai)
    · exact .inr (.inr (.inl hbj))
    · contradiction
    · exact .inr (.inr (.inr rfl))
    contradiction
  obtain ⟨hdp,hep⟩ := L.misses h A B
  have hni := L.single.not_book hi
  have hnj := L.single.not_book hj
  constructor
  · intro hs
    obtain ⟨H,ho,hsub,hr,hs,ht⟩ := L.open_two h hs
    obtain ⟨hi',hj'⟩ := hbooks H hsub
    have hav := ho.blocking_pair hi' hj' hij hdi hej hde (L.single.1.trans hsub)
      hni hnj L.packing L.gain hdp hep (by
        intro x hx hm
        have hh := hout hr ht _ hx hm
        have := ne_of_mem_of_not_mem hm hs
        tauto)
    obtain ⟨k,hk,hdk,hek,hall,_⟩ := ho.feasible.blocked_at
      (hd.off_core ho.feasible hsub) (he.off_core ho.feasible hsub) hav
    obtain ⟨u,hu,hdu,_⟩ := hd
    obtain rfl := ho.feasible.owner (hsub (mem_filter.mp hu).1) (mem_filter.mp hk).1 hdu hdk
    exact hn (.inl ⟨_,hu,hdk,hek,hall⟩)
  rintro ⟨k,hk,hdk,hek⟩ z hzr hzs
  obtain ⟨H,ho,hsub,hr,hs,ht⟩ := L.open_shared h (fun hx => hx z hzr hzs)
  obtain ⟨hi',hj'⟩ := hbooks H hsub
  have keep : ∃ t ∈ k, d ∉ t ∧ e ∉ t := by
    by_contra! hp
    exact hn (.inl ⟨k,hk,hdk,hek,fun q hq => or_iff_not_imp_left.mpr (hp _ hq)⟩)
  have avoid {u} (hu : u ∈ books (F \ C.B)) : s ∉ support u := fun hh =>
    C.red_out h.feasible L.red' (support_subset_occupied (mem_filter.mp hu).1 hh)
  exact ho.shared_trade hi' hj' hij hdi hej hde (L.single.1.trans hsub) hni hnj
    L.packing L.gain hdp hep (hout hr ht) (hsub (mem_filter.mp hk).1) hdk hek keep hs
    (avoid hk) (avoid hi) (avoid hj)

include h hi in
theorem PriorityJoin.marked_pair (J : C.PriorityJoin S T f g t)
    (A : C.SideBase S f m a d r) (B : C.SideBase T g k b e s)
    (hr : r ≠ t) (H : Retained t a r b s) (hn : ¬ C.Clashes d e) :
    ¬ C.Separate r s ∧ (C.OneTarget d e → Apart r s) :=
  (J.red_pair h A.contact B.contact hr H.join H.fixed.symm H.base.symm).trade h hi
    A.call B.call (A.ord_input h J.left) (B.ord_input h J.right) H.base.symm hn


end
end Tuza.ColorPlan

