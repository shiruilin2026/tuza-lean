import Tuza.ScarcePairs

/-! # The three-edge path obstruction for class B

In a putative path both endpoints of the middle unused edge occur
in another single with a contact on f. The vertex replaced at each
step moves along an edge of an ordinary book.
-/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable {x y z w u' v' : V}

def Shift (C : ColorPlan G F) (S : Finset (Sym2 V)) (f : Sym2 V)
    (T : Finset (Sym2 V)) (x y : V) :=
  ∃ U, T ≠ U ∧ ∃ z, s(z,y) ∈ U ∧ s(x,z) ∈ occupied (books (F \ C.B)) ∧
    ∃ p r, C.CommonContact S U f p r ∧ r ∉ extended G F

namespace Shift
include h

theorem shared (H : C.Shift S s(x,w) T x y) (ht : {T} ∈ F) (hq : s(x,y) ∈ T)
    (hn : s(x,w) ≠ s(x,y)) : False := by
  obtain ⟨U,hne,z,hz,hb,p,r,W,hr⟩ := H
  have hwz : w ≠ z := fun he => book_not_single h.feasible W.first hb (he ▸ W.left)
  have hwy : w ≠ y := fun he => hn (by rw [he])
  have hx : x ≠ y := (show G.Adj x y from
    triangle_subset_edges G ((h.feasible.valid _ ht).subset (mem_singleton_self _)) hq).ne
  have hU := (h.feasible.valid _ W.second).subset (mem_singleton_self _)
  obtain ⟨t,⟨hp,hR⟩|⟨hp,hR⟩⟩ := W.split
  · have hu := triangle_ends hU W.right hz (by simp [hp] : x ∈ _) (by simp : y ∈ _) hx
    exact hne (singleton_injective (h.feasible.owner ht W.second
      (by simpa using hq : s(x,y) ∈ _) (by simpa using hu)))
  obtain ⟨c,ha,hc⟩ := common_vertex_in_triangle hU W.right hz
  rw [hp,Sym2.mem_iff] at ha
  rw [Sym2.mem_iff] at hc
  have hh : t = z ∨ t = y := by grind only
  rw [hR] at hr
  apply hr
  rcases hh with rfl|rfl
  · exact mem_union_left _ (occupied_mono
      (fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1) hb)
  exact mem_union_left _ (IsFeasible.single_sub ht hq)

theorem opposite (H : C.Shift S s(z,w) T y x) (ht : {T} ∈ F) (hp : s(x,z) ∈ T)
    (hr : s(x,w) ∉ extended G F) (hx : x ≠ w) : False := by
  obtain ⟨U,hne,q,hq,_,p,r,W,_⟩ := H
  have hU := (h.feasible.valid _ W.second).subset (mem_singleton_self _)
  obtain ⟨a,ha,hb⟩ := common_vertex_in_triangle W.triad
    (by simp : s(z,w) ∈ _) (by simp : p ∈ _)
  rcases Sym2.mem_iff.mp ha with rfl|rfl
  · have hn : x ≠ a := (show G.Adj x a from
      triangle_subset_edges G ((h.feasible.valid _ ht).subset (mem_singleton_self _)) hp).ne
    have hu := triangle_ends hU hq W.right (by simp : x ∈ _) hb hn
    exact hne (singleton_injective (h.feasible.owner ht W.second
      (by simpa using hp : s(x,a) ∈ _) (by simpa using hu)))
  exact hr (mem_union_left _ (IsFeasible.single_sub W.second
    (triangle_ends hU hq W.right (by simp : x ∈ _) hb hx)))

theorem no_path (W : C.CommonContact S T f p r) (hr : r ∉ extended G F)
    (hq : s(x,y) ∈ T) (hn : s(x,y) ≠ p)
    (H : C.Shift S f T x y) (J : C.Shift S f T y x) : False := by
  have hT := (h.feasible.valid _ W.second).subset (mem_singleton_self _)
  have hh (a b : V) (h₁ : s(a,b) ∈ T) (h₂ : s(a,b) ≠ p)
      (ha : C.Shift S f T a b) (hb : C.Shift S f T b a) {z} (hp : p = s(a,z)) : False := by
    subst p
    obtain ⟨w,⟨hf,hr'⟩|⟨hf,hr'⟩⟩ := W.swap.split
    · subst f
      exact ha.shared h W.second h₁ (fun he => disjoint_left.mp (W.separate h.feasible)
        W.left (he.symm ▸ h₁))
    subst f r
    exact hb.opposite h W.second W.right hr (show G.Adj a w from
      triangle_subset_edges G W.triad (by simp : s(a,w) ∈ _)).ne
  obtain ⟨a,b,c,_,he,hp⟩ := triangle_common_order hT hq W.right hn
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hh _ _ hq hn H J hp
  rw [eq_swap] at hq hn
  exact hh _ _ hq hn J H hp

end Shift

end
end Tuza.ColorPlan

