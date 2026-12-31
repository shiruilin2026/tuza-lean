import Tuza.Core
import Mathlib.Combinatorics.Hall.Finite

/-!
# The two correction choices at a single (§3)

The Hall argument only uses the absence of a transversal among the retained
incidences. The second result is the geometry needed when two contacts at
a single have distinct demands and share their partner edge.
-/

namespace Tuza
open Finset Sym2

/-- If the three demands cannot be matched to distinct classes, the
remaining incidences can all be met by two demands or classes in total. -/
theorem two_choices {E : Type*} [Finite E] {S : Finset E}
    (hS : S.card = 3) (R : E → E → Prop)
    (hn : ¬∃ f : S → E, Function.Injective f ∧ ∀ i, R i.val (f i)) :
    ∃ L B : Finset E, L.card + B.card ≤ 2 ∧ L ⊆ S ∧
      (∀ r ∈ B, ∃ e ∈ S, R e r) ∧ ∀ e ∈ S, ∀ r, R e r → e ∈ L ∨ r ∈ B := by
  classical
  let := Fintype.ofFinite E
  let N (i : S) := univ.filter (R i.val)
  have hfail : ¬∀ A : Finset S, A.card ≤ (A.biUnion N).card := by
    intro hall
    obtain ⟨f, hf, hN⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
    exact hn ⟨f, hf, fun i => (mem_filter.mp (hN i)).2⟩
  obtain ⟨A, hA⟩ := not_forall.mp hfail
  let T : Finset E := A.image Subtype.val
  have ht : T ⊆ S := by
    intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    exact i.property
  refine ⟨S \ T, A.biUnion N, ?_, sdiff_subset, ?_, ?_⟩
  · have hcard : T.card = A.card := card_image_of_injective A Subtype.val_injective
    have := card_sdiff_add_card_eq_card ht
    omega
  · intro r hr
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hr
    exact ⟨i.val, i.property, (mem_filter.mp hi).2⟩
  · intro e he r her
    by_cases ht : e ∈ T
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
      exact .inr (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, her⟩⟩)
    exact .inl (mem_sdiff.mpr ⟨he, ht⟩)

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {S : Finset (Sym2 V)} {e e' f r r' : Sym2 V}

/-- Order the vertices of the single with the common endpoint first. -/
private theorem demand_shape (hS : S ∈ triangles G)
    (he : e ∈ S) (he' : e' ∈ S) (hne : e ≠ e') :
    ∃ a b c : V, S = tri a b c ∧ e = s(a,b) ∧ e' = s(a,c) := by
  obtain ⟨x,y,z,_,_,_,rfl⟩ := (mem_triangles G).mp hS
  induction e using Sym2.ind with | h a b =>
  obtain ⟨c,hc⟩ := page_form he
  rw [hc] at he' ⊢
  simp only [tri, mem_insert, mem_singleton] at he'
  rcases he' with h | h | h
  · exact False.elim (hne h.symm)
  · exact ⟨b, a, c, tri_swap _ _ _, Sym2.eq_swap, h⟩
  · exact ⟨a, b, c, rfl, rfl, h.trans Sym2.eq_swap⟩

/-- The two off-demand edges meet at the opposite vertex of the contact. -/
private theorem contact_shape {a b : V} (hf : f ≠ s(a, b)) (hr : r ≠ s(a, b))
    (ht : {s(a,b), f, r} ∈ triangles G) :
    ∃ d, G.Adj a d ∧ G.Adj b d ∧
      (f = s(a,d) ∧ r = s(b,d) ∨ f = s(b,d) ∧ r = s(a,d)) := by
  have hfr : f ≠ r := by
    rintro rfl
    have h3 := triangles_triple G _ ht
    rw [Finset.insert_eq_of_mem (mem_singleton_self _)] at h3
    have : ({s(a,b), f} : Finset (Sym2 V)).card ≤ 2 := card_le_two
    omega
  obtain ⟨x,y,z,_,_,_,he⟩ := (mem_triangles G).mp ht
  obtain ⟨d, hd⟩ := page_form (show s(a,b) ∈ tri x y z by rw [← he]; simp)
  rw [hd] at he
  have had : G.Adj d a := triangle_subset_edges G ht (show s(d,a) ∈ _ by rw [he]; simp [tri])
  have hbd : G.Adj b d := triangle_subset_edges G ht (show s(b,d) ∈ _ by rw [he]; simp [tri])
  refine ⟨d, had.symm, hbd, ?_⟩
  have hfm : f ∈ tri a b d := by rw [← he]; simp
  have hrm : r ∈ tri a b d := by rw [← he]; simp
  simp only [tri, mem_insert, mem_singleton, Sym2.eq_swap (a := d) (b := a)] at hfm hrm
  grind only

/-- If two different demands use the same partner edge, their remaining
edges together with the last demand form a graph triangle. -/
theorem shared_partner_triangle (hS : S ∈ triangles G) (he : e ∈ S) (he' : e' ∈ S)
    (hne : e ≠ e') (hf : f ∉ S) (hr : r ∉ S) (hr' : r' ∉ S) (hd : r ≠ r')
    (ht : {e,f,r} ∈ triangles G) (ht' : {e',f,r'} ∈ triangles G) :
    (S \ {e,e'}) ∪ {r,r'} ∈ triangles G := by
  obtain ⟨a,b,c,rfl,rfl,rfl⟩ := demand_shape hS he he' hne
  obtain ⟨d,_,hbd,hd₁⟩ := contact_shape (ne_of_mem_of_not_mem he hf).symm
    (ne_of_mem_of_not_mem he hr).symm ht
  obtain ⟨d',_,hcd,hd₂⟩ := contact_shape (ne_of_mem_of_not_mem he' hf).symm
    (ne_of_mem_of_not_mem he' hr').symm ht'
  obtain ⟨hab,hbc,hca⟩ := tri_distinct hS
  have hbc' : G.Adj b c := triangle_subset_edges G hS (by simp [tri] : s(b,c) ∈ tri a b c)
  have hh : d' = d ∧ r = s(b,d) ∧ r' = s(c,d) := by
    simp only [tri, mem_insert, mem_singleton] at hf
    rcases hd₁ with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
      rcases hd₂ with ⟨h3,h4⟩ | ⟨h3,h4⟩ <;>
      have heq := Sym2.eq_iff.mp (h1.symm.trans h3) <;> grind only [Sym2.eq_swap]
  obtain ⟨rfl, rfl, rfl⟩ := hh
  have heq : (tri a b c \ {s(a,b),s(a,c)}) ∪ {s(b,d'),s(c,d')} = tri b c d' := by
    ext i
    simp only [tri, mem_union, mem_sdiff, mem_insert, mem_singleton,
      Sym2.eq_swap (a := c) (b := a), Sym2.eq_swap (a := d') (b := b)]
    have hb : s(b,c) ≠ s(a,b) := by simp [hca, hab.symm]
    have hc : s(b,c) ≠ s(a,c) := by simp [hab.symm, hbc]
    grind only
  rw [heq]
  exact triangle_mem G hbc' hcd hbd.symm

end Tuza
