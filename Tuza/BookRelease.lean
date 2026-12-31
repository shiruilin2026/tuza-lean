import Tuza.QuietSides

/-! # At most one released base can lie on the four vertices of a book -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ : V}

theorem Calls.on_book (A : C.Calls f d) (hf : IsFeasible (triangles G) F)
    (hi : i ∈ books (F \ C.B)) (hon : ∀ v ∈ f, OnGroup i v) :
    f ∈ closings G i ∨ (f ∈ fixedEdges i ∧ d ∈ closings G i) := by
  obtain ⟨j,hj,hf',hd⟩ := A
  have hjF := (mem_sdiff.mp (mem_filter.mp (C.ordinary hj)).1).1
  by_cases hfi : f ∈ support i
  · obtain rfl := hf.owner (mem_sdiff.mp (mem_filter.mp hi).1).1 hjF hfi (fixed_subset _ hf')
    exact .inr ⟨hf',hd⟩
  exact .inl (mem_closings.mpr ⟨hf.support_edge hjF (fixed_subset _ hf'),hfi,hon⟩)

theorem Calls.on_book_unique (A : C.Calls f d) (B : C.Calls g e)
    (hf : IsFeasible (triangles G) F) (hi : i ∈ books (F \ C.B))
    (ha : ∀ v ∈ f, OnGroup i v) (hb : ∀ v ∈ g, OnGroup i v) : f = g := by
  have hv := hf.valid _ (mem_sdiff.mp (mem_filter.mp hi).1).1
  have hc := (mem_filter.mp hi).2
  have hcl := card_le_one.mp (hv.closings_card hc)
  rcases A.on_book hf hi ha with hf'|⟨hf',hd⟩ <;>
    rcases B.on_book hf hi hb with hg|⟨hg,he⟩
  · exact hcl _ hf' _ hg
  · exact (C.calls_free hf B (hcl _ hf' _ he ▸ A.base_core)).elim
  · exact (C.calls_free hf A (hcl _ hg _ hd ▸ B.base_core)).elim
  · have := hv.fixed_card (triangles_triple G)
    rw [ite_eq_left hc] at this
    exact card_le_one.mp (show (fixedEdges i).card ≤ 1 by omega) _ hf' _ hg

theorem Calls.no_cross (A : C.Calls s(x,z) d) (B : C.Calls s(y,w) e)
    (hf : IsFeasible (triangles G) F) (hi : i ∈ books (F \ C.B))
    (hx : s(x,w) ∈ support i) (hy : s(y,z) ∈ support i) (hne : x ≠ y) : False := by
  have heq := A.on_book_unique B hf hi (by
    intro t ht
    rcases Sym2.mem_iff.mp ht with rfl|rfl
    · exact ⟨_,hx,by simp⟩
    · exact ⟨_,hy,by simp⟩) (by
    intro t ht
    rcases Sym2.mem_iff.mp ht with rfl|rfl
    · exact ⟨_,hy,by simp⟩
    · exact ⟨_,hx,by simp⟩)
  have hx' := (show G.Adj x w from hf.support_edge
    (mem_sdiff.mp (mem_filter.mp hi).1).1 hx).ne
  rw [Sym2.eq_iff] at heq
  grind only

end Tuza.ColorPlan

