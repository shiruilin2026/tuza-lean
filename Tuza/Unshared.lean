import Tuza.UnsharedLists

/-! # Contact-level accounting for the two alternatives of Lemma 15.1 -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y R : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q d₁ d₂ f₁ f₂ : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ c δ : V}

include h in
/-- Different exterior contacts on the same long demand cannot
go to the same opposing single. This assertion does not require
the opposing single to be regular. -/
theorem PriorityJoin.fixed_contact (J : C.PriorityJoin S T f g t)
    (J' : C.PriorityJoin S T f k l) : g = k ∧ t = l := by
  obtain ⟨u, v, w, x, y, rfl, rfl, rfl, rfl, rfl, hn⟩ := J.shape h.feasible
  obtain ⟨α, β, z, he, hk, hl, _⟩ := named_contact J'.contact rfl
  have hm := J'.second
  have hh : (k = s(u, w) ∧ l = s(v, w)) ∨ (k = s(u, y) ∧ l = s(v, y)) := by
    rw [hk] at hm
    rw [hk, hl]
    simp only [book_sides, mem_insert, mem_singleton, Sym2.eq_iff, List.nodup_cons,
      List.nodup_nil, List.mem_cons, List.not_mem_nil] at hn he hm ⊢
    grind only
  rcases hh with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  have hwy : s(w, y) ∈ tri u w y := by simp [tri]
  have hvw : G.Adj v w := triangle_subset_edges G J.contact (by simp : s(v, w) ∈ _)
  have hvy : G.Adj v y := triangle_subset_edges G J'.contact (by simp : s(v, y) ∈ _)
  have hwy' : G.Adj w y := triangle_subset_edges G
    ((h.feasible.valid _ J.right).subset (mem_singleton_self _)) hwy
  have H : {s(w, y), s(v, w), s(v, y)} ∈ triangles G := by
    rw [insert_comm, ← tri_edges]
    exact triangle_mem G hvw hwy' hvy.symm
  exact (C.no_two_loose h (C.single_nonbase h.feasible J.right hwy) H
    (k := s(v, w)) (l := s(v, y)) (.inl ⟨J.outer, rfl⟩) (.inl ⟨J'.outer, rfl⟩)).elim

/-- All shared basics and possible additional same-short duties.
This is an upper set, so it can include duties already protected. -/
noncomputable def slotContacts (C : ColorPlan G F) (S : Finset (Sym2 V)) (f r d l : Sym2 V) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact C.sharedBasic f r l ∪ (triangles G).filter fun X =>
    ∃ T ∈ C.sameShorts f r d, ∃ g t, C.PriorityJoin S T f g t ∧ X = {f, g, t}

include h in
theorem slotContacts_bound :
    (C.slotContacts S f r d l).card ≤ C.longSlots f r d l := by
  classical
  unfold slotContacts longSlots
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  let D := (triangles G).filter fun X =>
    ∃ T ∈ C.sameShorts f r d, ∃ g t, C.PriorityJoin S T f g t ∧ X = {f, g, t}
  have aux (X) (hX : X ∈ D) := (mem_filter.mp hX).2
  choose T hT g t hJ he using aux
  refine card_le_card_of_injOn ?_ ?_ ?_
  · exact fun X => if hx : X ∈ D then T X hx else ∅
  · intro X hx
    change X ∈ D at hx
    change (if hx : X ∈ D then T X hx else ∅) ∈ C.sameShorts f r d
    rw [dite_eq_left hx]
    exact hT X hx
  intro X hx Y hy hxy
  change X ∈ D at hx
  change Y ∈ D at hy
  change (if hx : X ∈ D then T X hx else ∅) = (if hy : Y ∈ D then T Y hy else ∅) at hxy
  rw [dite_eq_left hx, dite_eq_left hy] at hxy
  have J' := hJ X hx
  rw [hxy] at J'
  obtain ⟨hg, ht⟩ := J'.fixed_contact h (hJ Y hy)
  rw [he X hx, he Y hy, hg, ht]

include h hinj in
/-- Every eligible long adjacency is either charged through the
slot contacts or through the matching of original short reds. -/
theorem PriorityJoin.slot_or_original
    (J : C.PriorityJoin S T f g t) (A : C.Giant S f e m a r i)
    (U : C.SideBase S f p q d l) (B : C.ShortSpoke T g k b s j)
    (hl : l ∉ extended G F) (H : C.LongEndpoint T g k b s t j) :
    {f, g, t} ∈ C.slotContacts S f r d l ∨ (C.OriginalShort T g k ∧ s = l) := by
  classical
  have hbase : {f, g, t} ∈ C.basicTriangles f :=
    C.mem_basicTriangles.mpr ⟨J.contact, g, C.single_nonbase h.feasible J.right J.second, t,
      J.outer, rfl⟩
  have shared : r = t ∨ l = t → {f, g, t} ∈ C.slotContacts S f r d l := by
    intro hrt
    exact mem_union_left _ (mem_filter.mpr ⟨hbase, by rcases hrt with rfl|rfl <;> simp⟩)
  by_cases heq : r = t ∨ l = t
  · exact .inl (shared heq)
  push Not at heq
  rcases (J.unshared_long h hinj A U B heq.1 heq.2 hl H).2 with H|⟨rfl, H⟩
  · exact .inr H
  have hm := (mem_sameShorts h.feasible).mpr ⟨_, _, _, _, B, H⟩
  exact .inl (mem_union_right _ (mem_filter.mpr ⟨J.contact, T, hm, g, t, J, rfl⟩))

end Tuza.ColorPlan
