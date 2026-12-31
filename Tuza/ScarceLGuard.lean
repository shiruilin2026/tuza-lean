import Tuza.ScarceThrough

/-! # No dispensable opposite at class L -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t n : Sym2 V}
    {u v w x y z α β γ : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (J : C.GuardLink u v x w y) (hn : [u,v,w,x,y].Nodup)
    (B : C.MarkedGuard u v x w y a d r b e s)

include J h hn in
theorem GuardLink.outer_fresh (A : C.SideBase (tri u v x) s(u,v) s(v,x) p l t)
    (hm : C.fullTriangles s(u,x) = ∅)
    (he : s(v,x) = s(α,β)) (hp : p = s(α,z)) (ht : t = s(β,z)) (hw : z ≠ w) :
    z ∉ [u,v,w,x,y] := by
  have hu : z ≠ u := by
    have ho := A.contact.out h.feasible J.left
    have heq := A.triangle
    rw [he,hp,ht,← book_sides] at heq
    have hd := tri_distinct heq
    clear * - ho he hp ht hd
    subst p t
    simp only [book_sides,mem_insert,mem_singleton,Sym2.eq_iff] at *
    grind only
  have h₃ : z ≠ v ∧ z ≠ x := by
    have hh := A.triangle
    rw [he,hp,ht,← book_sides] at hh
    have hd := tri_distinct hh
    rw [Sym2.eq_iff] at he
    grind only
  have hy : z ≠ y := by
    rintro rfl
    obtain ⟨k,hk⟩ := C.tag_of_red A.red
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · subst p t
      have hx := tip_edge u v x
      have hy := tip_edge u w z
      have h₁ : G.Adj u x := triangle_subset_edges G
        ((h.feasible.valid _ J.left).subset (mem_singleton_self _)) hx
      have h₂ : G.Adj u z := triangle_subset_edges G
        ((h.feasible.valid _ J.right).subset (mem_singleton_self _)) hy
      have h₄ : G.Adj x z := triangle_subset_edges G A.triangle (by simp : s(x,z) ∈ _)
      have hh := C.mem_fullTriangles.mpr ⟨triangle_mem G h₁ h₄ h₂.symm,
        s(u,z),C.single_edge_blue h.feasible J.right hy,_,A.red,book_sides ..⟩
      exact notMem_empty _ (hm ▸ hh)
    subst p t
    have hwz : s(w,z) ∈ tri u w z := by simp [book_sides]
    have hd := C.unique_tagged_end h J.right hwz J.second
      (by simp : z ∈ _) (by simp : w ∈ _)
      (show C.Tag s(z,v) k by rw [eq_swap]; exact hk)
      (show C.Tag s(w,v) s(v,w) by rw [eq_swap]; exact .inl ⟨J.outer,rfl⟩)
      (by rw [eq_swap]; exact triangle_subset_edges G A.triangle (by simp))
      (by rw [eq_swap]; exact triangle_subset_edges G J.contact (by simp))
    exact hw hd
  simp [hu,h₃,hw,hy]

include h hi J B hn in
theorem MarkedGuard.inner_chord : ∃ α, ∀ p l t,
    C.SideBase (tri u v x) s(u,v) s(u,x) p l t → ¬(α ∈ p ∧ α ∈ t) →
    ¬ C.Separate t s(x,y) := by
  obtain ⟨i,j,α,he,ha,hr,_⟩ := named_contact B.first.triangle rfl
  refine ⟨α,?_⟩
  intro p l t A hα
  obtain ⟨i',j',z,he',hp,ht,_⟩ := named_contact A.triangle rfl
  have hz := A.common_tip h J.left J.right he' hp ht
  have hα' := B.first.common_tip h J.right J.left he ha hr
  have hne : z ≠ α := by rintro rfl; exact hα (by simp [hp,ht])
  have h₁ : a ≠ p ∧ r ≠ t := by
    clear * - hz hα' hne he he' ha hr hp ht
    subst p t a r
    simp only [ne_eq,Sym2.eq_iff,List.mem_cons,List.not_mem_nil] at *
    grind only
  have h₂ : Apart s(w,y) t ∧ Apart s(w,y) p := by
    subst p t
    rw [Sym2.eq_iff] at he'
    simp at hz hn
    constructor <;> intro c hc hc' <;> rw [Sym2.mem_iff] at hc hc' <;> grind only
  exact B.retained_chord h hi J A ⟨B.left,h₁.2,h₁.1⟩
    ⟨B.right,B.second.avoid_red h₂.1,B.second.avoid_base h₂.2⟩ (A.inner_ne hn)

include h hi J B hn in
theorem MarkedGuard.outer_chord (hm : C.fullTriangles s(u,x) = ∅)
    (A : C.SideBase (tri u v x) s(u,v) s(v,x) p l t) (hw : ¬(w ∈ p ∧ w ∈ t)) :
    ¬ C.Separate t s(x,y) := by
  obtain ⟨i,j,z,he,hp,ht,_⟩ := named_contact A.triangle rfl
  have hne : z ≠ w := by rintro rfl; exact hw (by simp [hp,ht])
  have hz := J.outer_fresh h hn A hm he hp ht hne
  have off : (Apart s(u,y) t ∧ Apart s(u,y) p) ∧ (Apart s(w,y) t ∧ Apart s(w,y) p) ∧
      t ≠ s(v,w) := by
    clear * - hn he hp ht hz
    subst p t
    rw [Sym2.eq_iff] at he
    simp at hn hz
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,by rw [ne_eq,Sym2.eq_iff]; grind only⟩
    all_goals intro c hc hc'; rw [Sym2.mem_iff] at hc hc'; grind only
  exact B.retained_chord h hi J A
    ⟨B.left,B.first.avoid_red off.1.1,B.first.avoid_base off.1.2⟩
    ⟨B.right,B.second.avoid_red off.2.1.1,B.second.avoid_base off.2.1.2⟩ off.2.2

include h in
theorem three_avoid_tip (hs : {S} ∈ F) (hg : g ∈ S) (hgf : g ≠ f)
    (D : Three (C.BaseKey g)) (x : V) (q : Sym2 V)
    (hbad : ∀ p l t, C.SideBase S f g p l t → ¬(x ∈ p ∧ x ∈ t) → ¬ C.Separate t q) :
    False := by
  let Q (k : Sym2 V) := ∃ p l t, C.SideBase S f g p l t ∧ C.Tag t k ∧ ¬ (x ∈ p ∧ x ∈ t)
  have H : Two (fun k => C.BaseKey g k ∧ Q k) := by
    apply D.keep_two
    intro k l H J hn hm
    obtain ⟨p,d,r,A,hr⟩ := H.as_side hg hgf
    obtain ⟨b,e,s,B,hs'⟩ := J.as_side hg hgf
    have h₁ : x ∈ p ∧ x ∈ r := by_contra fun hh => hn ⟨_,_,_,A,hr,hh⟩
    have h₂ : x ∈ b ∧ x ∈ s := by_contra fun hh => hm ⟨_,_,_,B,hs',hh⟩
    exact (C.same_tip_tag h hs hg hg A.triangle B.triangle hr hs'
      h₁.1 h₁.2 h₂.1 h₂.2).2
  obtain ⟨_,_,⟨_,_,_,_,A,ha,hx⟩,⟨_,_,_,_,B,hb,hy⟩,hne⟩ := H
  exact (tag_diff_separate h.feasible ha hb hne).via h.feasible
    (hbad _ _ _ A hx) (hbad _ _ _ B hy)

include h hi in
theorem PriorityL.guard (A : C.PriorityL S f m r) (W : C.CommonContact S T f g t)
    (ht : t ∉ extended G F)
    (hempty : ∀ e ∈ S, e ≠ f → e ≠ m → C.fullTriangles e = ∅) : ¬ C.Dispensable T {f,g,t} := by
  intro hd
  have J := W.join ht
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
  rw [← book_sides] at hd
  obtain ⟨_,_,_,_,_,_,B⟩ := GuardLink.marked J h hi hd
  have hm := A.side
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at hm
  rcases hm.resolve_left A.diff with rfl|rfl
  · obtain ⟨α,H⟩ := B.inner_chord h hi J hn
    exact three_avoid_tip h W.first A.side A.diff A.options α _ H
  have h₁ : s(u,x) ≠ s(u,v) := by simp at hn; rw [ne_eq,Sym2.eq_iff]; grind only
  have h₂ : s(u,x) ≠ s(v,x) := by simp at hn; rw [ne_eq,Sym2.eq_iff]; grind only
  exact three_avoid_tip h W.first A.side A.diff A.options w s(x,y)
    (fun _ _ _ H => B.outer_chord h hi J hn (hempty _ (tip_edge ..) h₁ h₂) H)


end
end Tuza.ColorPlan

