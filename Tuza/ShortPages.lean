import Tuza.ShortMark

/-! # Independent page selection among the remaining matched K labels (§15)

Draw the page that stays protected. The short spoke on the other
page can be used for an omission. -/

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
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


def drawPage (i : PageGroup (Sym2 V)) (b : Bool) :=
  if hi : i.card = 2 then
    ((Fintype.equivOfCardEq (show Fintype.card Bool = Fintype.card i by simp [hi])) b).val
  else ∅

omit [DecidableEq V] [Fintype V] in
theorem drawPage_pair (hi : i.card = 2) :
    drawPage i false ∈ i ∧ drawPage i true ∈ i ∧
      ∀ t ∈ i, t = drawPage i false ∨ t = drawPage i true := by
  let p := Fintype.equivOfCardEq (show Fintype.card Bool = Fintype.card i by simp [hi])
  simp only [drawPage,dite_eq_left hi]
  refine ⟨(p false).property,(p true).property,?_⟩
  intro t ht
  obtain ⟨b,hb⟩ := p.surjective ⟨t,ht⟩
  cases b
  · exact .inl (congrArg Subtype.val hb.symm)
  exact .inr (congrArg Subtype.val hb.symm)

def shortPage (i : PageGroup (Sym2 V)) (a : Sym2 V) (σ : PageGroup (Sym2 V) → Bool) :=
  a ∉ drawPage i (σ i)

omit [Fintype V] in
private theorem fixed_of_every (hm : a ∈ support i) (ha : ∀ p ∈ i, a ∈ p) :
    a ∈ fixedEdges i := mem_filter.mpr ⟨hm,ha⟩

namespace ShortSpoke
variable (A : C.ShortSpoke S f e a r i)
include A

theorem selected_half : mass (shortPage i a) = 1/2 := by
  obtain ⟨h₁,h₂,h₃⟩ := drawPage_pair (mem_filter.mp A.book).2
  have hmem : a ∈ drawPage i false ∨ a ∈ drawPage i true := by
    obtain ⟨p,hp,ha⟩ := mem_biUnion.mp A.spoke
    rcases h₃ _ hp with rfl|rfl
    · exact .inl ha
    exact .inr ha
  have hnot : ¬(a ∈ drawPage i false ∧ a ∈ drawPage i true) := by
    rintro ⟨hx,hy⟩
    refine A.off (mem_biUnion.mpr ⟨i,(mem_filter.mp A.book).1,?_⟩)
    refine fixed_of_every A.spoke ?_
    intro p hp
    rcases h₃ _ hp with rfl|rfl
    · exact hx
    exact hy
  have hf (σ) : shortPage i a (Tickets.flip i σ) ↔ ¬shortPage i a σ := by
    simp only [shortPage,Tickets.flip,↓reduceIte]
    cases σ i <;> simp only [Bool.not_false,Bool.not_true] <;> tauto
  simpa [mass] using Tickets.exact_half
    (P := fun _ => True) (fun _ => Iff.rfl) hf

include h
theorem page_split (B : C.ShortSpoke T g k b s j)
    (W : C.PriorityJoin S T f g t) (hrs : r ≠ s) (hab : a ≠ b)
    (hw : {f,g,t} ∉ C.longObligations f r) (hw' : {f,g,t} ∉ C.longObligations g s)
    (σ : PageGroup (Sym2 V) → Bool) :
    ¬shortPage i a σ ∨ ¬shortPage j b σ := by
  have hrt : r ≠ t := W.flip.not_obligated h (by
    rw [insert_comm]
    exact fun ht => hw (mem_union_left _ (mem_obligations.mpr ht)))
  have hst : s ≠ t := W.not_obligated h fun ht =>
    hw' (mem_union_left _ (mem_obligations.mpr ht))
  have hp := (W.requests h A.side_contact B.side_contact B.outer hrt hst hrs hab).spokes h
    A.ordinary B.ordinary
  obtain ⟨hb,hall⟩ := hp.at_book h.feasible B.book B.spoke
  have he := h.feasible.owner (mem_sdiff.mp (mem_filter.mp A.book).1).1
    (mem_sdiff.mp (mem_filter.mp B.book).1).1 A.spoke hb
  subst i
  have hm : drawPage j (σ j) ∈ j := by
    obtain ⟨h₁,h₂,_⟩ := drawPage_pair (mem_filter.mp B.book).2
    cases σ j
    · exact h₁
    exact h₂
  simpa [shortPage] using hall _ hm

/-- No subsequent prepayment can spoil the matching argument. -/
theorem matched_split {ι : Type*} {D : Finset ι} {L P : ι → Sym2 V}
    (M : ShortGrouping D L P) (Q : Finset ι)
    {X Y : ι} (hx : X ∈ M.eligible Q) (hy : Y ∈ M.eligible Q) (hne : X ≠ Y)
    (hXL : L X = r) (hXP : P X = a)
    (B : C.ShortSpoke T g k (P Y) (L Y) j)
    (W : C.PriorityJoin S T f g t)
    (hw : {f,g,t} ∉ C.longObligations f r) (hw' : {f,g,t} ∉ C.longObligations g (L Y))
    (σ : PageGroup (Sym2 V) → Bool) :
    ¬shortPage i a σ ∨ ¬shortPage j (P Y) σ :=
  A.page_split h B W (fun he => hne ((M.distinct Q).1 hx hy (hXL.trans he)))
    (fun he => hne ((M.distinct Q).2 hx hy (hXP.trans he))) hw hw' σ

end ShortSpoke
end
end Tuza.ColorPlan
