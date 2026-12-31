import Tuza.DuoJoint

/-! # Vacancy forced by two shared options and distinct old reds -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {α x y z w u v : V}
open Tuza.Requests
open scoped Classical

namespace ShortDuo
variable (D : C.ShortDuo S e f g r s)
include h D

theorem not_doubled_gap (hn : r ≠ s) (hb : b ∈ S) (hab : a ≠ b)
    (H : Two (fun k => C.ExteriorOption a k ∧ C.ExteriorOption b k)) : a ≠ g := by
  rintro rfl
  rw [D.different_face h,mem_insert,mem_insert,mem_singleton] at hb
  rcases (hb.imp_right fun hh => hh.resolve_right hab.symm) with rfl|rfl
  · obtain ⟨k,⟨A,B⟩,hks⟩ := H.avoid s
    exact D.different h B.2 ((D.third_key h hn (.inr A.2)).resolve_right hks).symm
  obtain ⟨k,⟨A,B⟩,hkr⟩ := H.avoid r
  exact D.swap.different h B.2 ((D.third_key h hn (.inr A.2)).resolve_left hkr).symm

theorem orient_doubled (hn : r ≠ s) (A : C.DuoDouble S) :
    ∃ α x y u v, S = tri α x y ∧ e = s(α,x) ∧ f = s(α,y) ∧ C.DoubleOption α x y u v := by
  obtain ⟨α,x,y,u,v,rfl,M⟩ := A
  have ha : s(α,x) ∈ tri α x y := by simp [tri]
  have hb : s(α,y) ∈ tri α x y := tip_edge _ _ _
  have hl := M.has_left h.feasible
  have hr := M.swap.has_left h.feasible
  have hl' := M.flip.has_left h.feasible
  have hr' := M.swap.flip.has_left h.feasible
  have hab := M.different h.feasible
  have hag := D.not_doubled_gap h hn hb hab ⟨_,_,⟨hl,hr⟩,⟨hl',hr'⟩,M.red_ne⟩
  have hbg := D.not_doubled_gap h hn ha hab.symm ⟨_,_,⟨hr,hl⟩,⟨hr',hl'⟩,M.red_ne⟩
  rw [D.different_face h,mem_insert,mem_insert,mem_singleton] at ha hb
  rcases (ha.imp_right fun hh => hh.resolve_right hag) with ha|ha <;>
    rcases (hb.imp_right fun hh => hh.resolve_right hbg) with hb|hb
  · exact False.elim (hab (ha.trans hb.symm))
  · exact ⟨_,_,_,_,_,rfl,ha.symm,hb.symm,M⟩
  · exact ⟨_,_,_,_,_,tri_swap_last _ _ _,hb.symm,ha.symm,M.swap⟩
  exact False.elim (hab (ha.trans hb.symm))

include hi in
theorem vacant_two (hn : r ≠ s) (A : C.ExteriorOption e k) (B : C.ExteriorOption f k) :
    C.fullTriangles g = ∅ := by
  by_contra he
  obtain ⟨l,L⟩ := base_triangles_nonempty ((nonempty_iff_ne_empty.mpr he).mono (D.third_lists h hn).1)
  obtain ⟨_,hk,hl⟩ := three_base_keys h hi D.single D.left D.right D.third D.ef D.eg D.fg A.2 B.2 L
  exact A.1 (hk.symm ▸ hl)

end ShortDuo
end
end Tuza.ColorPlan
