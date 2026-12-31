import Tuza.OpposingSpoke
import Tuza.PairedDemand
import Tuza.BookCorners

/-! # Two different spoke books force both spokes of each adjacent choice (§13.3) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T R : Finset (Sym2 V)}
    {e f g b k m : Sym2 V} {a x y u v p r : V} {P Q : PageGroup (Sym2 V)}

/-- Regular neighbors through a particular basic demand, counted as singles. -/
noncomputable def regularAlong (C : ColorPlan G F) (S : Finset (Sym2 V)) (e : Sym2 V) := by
  classical
  exact (triangles G).filter fun T => ∃ b k m R, C.CommonContact S T e b k ∧
    k ∉ extended G F ∧ C.Regular T m R

theorem mem_regularAlong (h : IsFeasible (triangles G) F) :
    T ∈ C.regularAlong S e ↔ ∃ b k m R, C.CommonContact S T e b k ∧ k ∉ extended G F ∧
      C.Regular T m R := by
  classical
  exact ⟨fun ht => (mem_filter.mp ht).2,fun ht =>
    mem_filter.mpr ⟨by obtain ⟨_,_,_,_,W,_⟩ := ht
                       exact (h.valid _ W.second).subset (mem_singleton_self _),ht⟩⟩

/-- Present a given spoke with its base endpoint first. -/
theorem corners_at_spoke (h : IsFeasible (triangles G) F) (hi : P ∈ books (F \ C.B))
    (ho : s(x,u) ∈ support P) (hn : s(x,u) ∉ core (F \ C.B)) :
    (∃ p r, C.Corners P x p u r) ∨ (∃ p r, C.Corners P u p x r) := by
  obtain ⟨α,β,γ,δ,K⟩ := corners_of_book h hi
  have H := K.rib ho hn
  have hnd := K.distinct
  simp at hnd
  have flip {v w z b} (hv : (v = α ∧ w = β) ∨ (v = β ∧ w = α))
      (hz : (z = γ ∧ b = δ) ∨ (z = δ ∧ b = γ)) :
      C.Corners P v w z b := by
    refine ⟨hi,?_,?_,?_⟩
    · rw [K.shape]
      rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact pair_comm _ _
      · simp only [tri_swap v w]
      · simp only [tri_swap v w]; exact pair_comm _ _
    · simp; grind only
    rw [K.fixed]
    rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    rw [Sym2.eq_swap]
  have orient {v w} (hv : v = α ∨ v = β) (hw : w = γ ∨ w = δ) :
      ∃ p r, C.Corners P v p w r := by
    rcases hv with rfl|rfl <;> rcases hw with rfl|rfl
    · exact ⟨_,_,flip (.inl ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl⟩)⟩
    · exact ⟨_,_,flip (.inl ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩)⟩
    · exact ⟨_,_,flip (.inr ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl⟩)⟩
    exact ⟨_,_,flip (.inr ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩)⟩
  exact H.imp (fun hh => orient hh.1 hh.2) (fun hh => orient hh.1 hh.2)

/-- Explicit description of the page opposite xu. -/
theorem Corners.options (K : C.Corners P x p u r) (h : IsFeasible (triangles G) F)
    (he : e ∈ C.conflictSet s(x,u)) : e = s(x,u) ∨ e = s(x,r) ∨ e = s(p,r) := by
  rcases mem_conflictSet.mp he with hh|⟨hn,j,hj,hx,_,hall⟩
  · exact .inl hh
  have hm := (K.spoke_iff.mpr (show Rib x p u r x u from by simp [Rib])).1
  obtain rfl := h.owner (mem_sdiff.mp (mem_filter.mp K.book).1).1 (mem_sdiff.mp hj).1 hm hx
  have hn' := K.distinct
  simp at hn'
  have hmiss : s(x,u) ∉ tri x p r := by
    simp only [book_sides,mem_insert,mem_singleton,Sym2.eq_iff]
    grind only
  have hr := (hall (tri x p r) (by rw [K.shape]; simp)).resolve_left hmiss
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at hr
  exact .inr (hr.resolve_left fun hh => hn (mem_biUnion.mpr ⟨_,hj,by rw [K.fixed,hh]; simp⟩))

theorem conflict_support (h : IsFeasible (triangles G) F) (hi : P ∈ books (F \ C.B))
    (ho : f ∈ support P) (he : e ∈ C.conflictSet f) : e ∈ support P := by
  rcases mem_conflictSet.mp he with rfl|⟨_,j,hj,hx,he,_⟩
  · exact ho
  obtain rfl := h.owner (mem_sdiff.mp (mem_filter.mp hi).1).1 (mem_sdiff.mp hj).1 ho hx
  exact he

namespace SpokeFan
variable (A : C.SpokeFan a x y u P Q) (h : IsOptimal (triangles G) F) (hpq : P ≠ Q)
include A h

theorem paired_hit (W : C.CommonContact (tri a x y) T s(x,y) b k)
    (hk : k ∉ extended G F) (L : C.Regular T m R) :
    ∃ e ∈ R.erase m, e ∈ C.conflictSet s(x,u) := by
  have hn := A.distinct h.feasible
  simp at hn
  exact W.short_conflict h hk L (by simp [tri]) (by rw [ne_eq,Sym2.eq_iff]; grind only)
    A.spoke A.outer A.contact (A.red_ne W.triad).symm

omit A h in
theorem swapped (ht : T ∈ C.regularAlong (tri a x y) s(x,y)) :
    T ∈ C.regularAlong (tri a y x) s(y,x) := by rw [tri_swap_last,Sym2.eq_swap]; exact ht

include hpq

theorem separate : Disjoint (support P) (support Q) :=
  h.feasible.disjoint (mem_sdiff.mp (mem_filter.mp A.first).1).1
    (mem_sdiff.mp (mem_filter.mp A.second).1).1 hpq

theorem missing : ¬ OnGroup P y := by
  intro hy
  have hx := ((h.feasible.mono sdiff_subset).across_single (C.single_ordinary A.single)
    (by simp [tri] : s(x,y) ∈ _) A.first A.left hy).1
  exact disjoint_left.mp (A.separate h hpq) hx A.right

theorem forced_pair (ht : T ∈ C.regularAlong (tri a x y) s(x,y)) :
    ∃ v w t, s(v,w) ∈ T ∧ s(v,t) ∈ C.conflictSet s(x,u) ∧ s(w,t) ∈ C.conflictSet s(y,u) ∧
      t ≠ x ∧ t ≠ y ∧ s(v,w) ≠ s(x,y) := by
  obtain ⟨b,k,m,R,W,hk,L⟩ := (mem_regularAlong h.feasible).mp ht
  obtain ⟨e,he,hce⟩ := A.paired_hit h W hk L
  have W' : C.CommonContact (tri a y x) T s(y,x) b k := by rw [tri_swap_last,Sym2.eq_swap]; exact W
  obtain ⟨f,hf,hcf⟩ := A.flip.paired_hit h W' hk L
  have heP := conflict_support h.feasible A.first A.left hce
  have hfQ := conflict_support h.feasible A.second A.right hcf
  have hef : e ≠ f := fun hh => disjoint_left.mp (A.separate h hpq) heP (hh.symm ▸ hfQ)
  have hm := L.unused
  obtain ⟨hem,hme⟩ := mem_erase.mp he
  obtain ⟨hfm,hmf⟩ := mem_erase.mp hf
  have hR : R = {m,e,f} := (eq_of_subset_of_card_le
    (insert_subset L.chosen (insert_subset hme (singleton_subset_iff.mpr hmf)))
    (by rw [triangles_triple _ _ L.triangle]; simp [hem.symm,hfm.symm,hef])).symm
  obtain ⟨v,w,t,rfl,rfl,rfl,_⟩ := named_contact L.triangle hR
  refine ⟨v,w,t,hm,hce,hcf,?_,?_,?_⟩
  · exact fun heq => A.flip.missing h hpq.symm ⟨_,hfQ,by simp [heq]⟩
  · exact fun heq => A.missing h hpq ⟨_,heP,by simp [heq]⟩
  exact fun heq => disjoint_right.mp (W.separate h.feasible) hm (heq.symm ▸ W.left)

end SpokeFan
end Tuza.ColorPlan
