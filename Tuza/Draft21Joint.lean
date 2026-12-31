import Tuza.Draft21Ordinary

/-! §§14, 21. A common heads draw resolves every contact between
the two families. No independence from any other auxiliary draw is
needed for this implication. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {T : Edges V} {e f r : Sym2 V} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
  {K : C.BlockKit} {X : C.RegularIndex} {B : Finset (Fin (singleCount F))}

namespace DraftFamily
variable (A : X.DraftFamily K B) {i j : B}

namespace Permissions
variable {A} {P : A.Permissions} {J : Type*} [Fintype J] {D : C.TicketSheet J}
    {U : Draft14.Supply F} {E : Finset (Fin (singleCount F))}
    {m : Fin (singleCount F)} {Q : X.Orders} {Y : Draft14.Coin V → C.MarkBuy}
    {s : Draw (ContactIndex V)} {σ : C.B → Fin 3} {c : V → Bool}
    {Z : C.MarkBuy} {b : Bool}

include h hi in
theorem cross (ho : B ⊆ X.outsideSites) (hd : Disjoint E B)
    (H : Draft14.Protected X E (P.supply U) (D.guard18 h hi) Q Y)
    (hm : m ∈ E) (L : C.PriorityJoin (X.entry i) (X.entry m) e f r)
    (ht : ({e,f,r} : Edges V) ∈ (A.row i).requests)
    (hg : ¬P.gate i {e,f,r} true s) (hn : ¬ K.secured true σ c {e,f,r}) :
    D.safe (D.guard18 h hi) (Y s) true σ c {e,f,r} := by
  have hm' := disjoint_left.mp hd hm
  have hne := ne_of_mem_of_not_mem i.property hm'
  have I := L.flip.incidence h.feasible
  rw [insert_comm f e] at I
  have nr := X.no_partner_regular h I (ho i.property) hne (X.incident_meets (L.incidence h.feasible))
  by_contra hmiss
  rcases H s K true σ c m hm _ _ _ I hn hmiss with
    ⟨hr,_⟩|⟨_,_,_,_,_,_,_,_,hfl|⟨_,hs,_⟩⟩
  · exact nr hr
  · contradiction
  rw [P.supply_eq h hi ht hm' (X.incident_meets I)] at hs
  exact hg hs

include h hi in
theorem shared_hit (ho : B ⊆ X.outsideSites) (hd : Disjoint E B)
    (H : Draft14.Protected X E (P.supply U) (D.guard18 h hi) Q Y)
    {W : Draft14.Coin V → C.MarkBuy} {u : Draft14.Coin V → C.MarkTally}
    (H' : P.Settled D (D.guard18 h hi) W u)
    (hy : ∀ b σ c, Y s b σ c ⊆ Z b σ c) (hw : ∀ b σ c, W s b σ c ⊆ Z b σ c)
    (hm : m ∈ E) (L : C.PriorityJoin (X.entry i) (X.entry m) e f r)
    (hn : ¬ K.secured b σ c {e,f,r}) : D.safe (D.guard18 h hi) Z b σ c {e,f,r} := by
  by_contra hmiss
  have hne : X.entry m ≠ X.entry i := fun hh =>
    disjoint_left.mp hd hm (X.entry.injective hh ▸ i.property)
  obtain ⟨rfl,hb,hg⟩ := H'.basic h hi hw L hne b σ c hn hmiss
  exact hmiss (safe_larger (hy true σ c) (cross h hi ho hd H hm L hb.1 hg hn))

/-- On the outside of the combined family, either a short or long
designation of §14 applies, or the exact complementary fraction of
a §21 quote. -/
def leaves (P : A.Permissions) (E : Finset (Fin (singleCount F))) (U : Draft14.Supply F)
    (i : Fin (singleCount F)) (T : Edges V) (b : Bool) (s : Draw (ContactIndex V)) :=
  ∃ j ∈ X.outsideSites, j ∉ E ∪ B ∧ ∃ e f r,
    C.PriorityJoin (X.entry i) (X.entry j) e f r ∧ T = {e,f,r} ∧
    ((i ∈ E ∧ (b = false ∨ (b = true ∧ P.supply U i T b s ∧
      ∃ g, C.AtM (X.entry i) g ∧ T ∈ C.basicTriangles g))) ∨
     ∃ h : i ∈ B, b = true ∧ T ∈ (A.row ⟨i,h⟩).requests ∧ ¬P.gate ⟨i,h⟩ T true s)

include h hi in
theorem jointly (ho : B ⊆ X.outsideSites) (hd : Disjoint E B)
    (H : Draft14.Protected X E (P.supply U) (D.guard18 h hi) Q Y)
    {W : Draft14.Coin V → C.MarkBuy} {u : Draft14.Coin V → C.MarkTally}
    (H' : P.Settled D (D.guard18 h hi) W u)
    {Q' : X.Orders} (hq : ∀ i : B, ∀ T ∈ (A.row i).requests, X.fulfills i T Q' true)
    (hy : ∀ b σ c, Y s b σ c ⊆ Z b σ c) (hw : ∀ b σ c, W s b σ c ⊆ Z b σ c)
    (hm : m ∈ E ∪ B) (I : C.Incidence (X.entry m) T e r)
    (hd' : ¬ C.Dispensable (X.entry m) T ∨ r ∉ extended G F)
    (hn : ¬ K.secured b σ c T) (hs : ¬ D.safe (D.guard18 h hi) Z b σ c T) :
    (∃ j, T = (D.row j).contact ∧ (D.row j).required b c) ∨
    (X.ToRegular m T ∧ X.fulfills m T (X.combineOrders (fun a : Bool => if a then Q else Q')) b) ∨
    P.leaves E U m T b s := by
  let R (a : Bool) : X.Orders := if a then Q else Q'
  rcases mem_union.mp hm with hm|hm
  · rcases H s K b σ c m hm T e r I hn (fun h => hs (safe_larger (hy b σ c) h)) with
      ⟨hr,hf⟩|⟨j,hj,hje,_,f,t,L,rfl,hpass⟩
    · exact .inr (.inl ⟨hr,X.fulfill_lift (B := R) true hf⟩)
    refine .inr (.inr ⟨j,hj,?_,e,f,t,L,rfl,.inl ⟨hm,hpass⟩⟩)
    intro hu
    have hb := (mem_union.mp hu).resolve_left hje
    have Hs := shared_hit h hi (i := ⟨j,hb⟩) (b := b) (σ := σ) (c := c)
      ho hd H H' hy hw hm L.flip
    rw [insert_comm f e] at Hs
    exact hs (Hs hn)
  let i : B := ⟨m,hm⟩
  rcases H'.protected_hits i b σ c s T e r I hd' hn with
    hhit|ht|⟨rfl,⟨ht,j,hj,d,p,t,L,rfl⟩,hg⟩
  · exact (hs (safe_larger (hw b σ c) hhit)).elim
  · exact .inl ht
  by_cases hr : X.ToRegular m {d,p,t}
  · exact .inr (.inl ⟨hr,X.fulfill_lift (B := R) false (hq i _ ht)⟩)
  have hj' : j ∈ X.outsideSites :=
    mem_sdiff.mpr ⟨mem_univ _,fun hh => hr ⟨⟨j,hh⟩,p,d,t,(L.common h.feasible).swap,
      insert_comm _ _ _⟩⟩
  refine .inr (.inr ⟨j,hj',?_,d,p,t,L,rfl,.inr ⟨hm,rfl,ht,hg⟩⟩)
  intro hu
  exact hs (shared_hit h hi ho hd H H' hy hw ((mem_union.mp hu).resolve_right hj) L hn)

end Permissions
end DraftFamily
end
end Tuza.ColorPlan.RegularIndex
