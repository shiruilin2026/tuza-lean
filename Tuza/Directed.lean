import Tuza.PageMap
import Tuza.Successor
import Tuza.Cyclic

/-!
# Cyclic orientation of residual triangles

Use the successor book of each active page to construct the directed map.
The tip is intrinsic to a spoke, so two consecutive spokes cannot follow
one another in both directions. On a triangle this forces a directed cycle.
-/

namespace Tuza
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {L K : GroupFamily (Sym2 V)} {v t : Finset (Sym2 V)} {e f : Sym2 V}

local notation "T" => residual (triangles G) L K
local notation "P" => pagesInUse (residual (triangles G) L K) L

/-- The next spoke leaves the tip of the previous spoke. -/
def TipTurn (L : GroupFamily (Sym2 V)) (e f : Sym2 V) : Prop :=
  ∃ x y, TipAt L e x ∧ TipAt L f y ∧ f = s(x,y) ∧ x ≠ y

theorem TipTurn.asymm (h : IsFeasible (triangles G) L) (h₁ : TipTurn L e f) :
    ¬TipTurn L f e := by
  obtain ⟨x,y,hx,hy,hf,hne⟩ := h₁
  rintro ⟨a,b,ha,hb,he,_⟩
  obtain rfl := TipAt.unique h hy ha
  obtain rfl := TipAt.unique h hx hb
  have heq : e = f := by rw [he,hf,Sym2.eq_swap]
  exact hne (TipAt.unique h (heq ▸ hx) hy)

theorem IsOptimal.hard_used_page (h : IsOptimal (triangles G) L)
    (hs : K ⊆ L) (hn : NoLocal T K 6) (hv : v ∈ P) : HardPage T v := by
  obtain ⟨g,hg,hvg⟩ := mem_biUnion.mp hv
  obtain ⟨hgL,hd⟩ := mem_filter.mp hg
  obtain ⟨a,ha,hag⟩ := not_disjoint_iff.mp hd
  obtain ⟨u,hu,hau⟩ := mem_biUnion.mp ha
  exact h.every_hard hs hn hu
    (mem_filter.mpr ⟨hgL,not_disjoint_iff.mpr ⟨a,hau,hag⟩⟩) hvg

/-- Two opposed spokes from the successor book work for all triangles
through this page, and both leave its tip. -/
theorem IsOptimal.next_spokes (h : IsOptimal (triangles G) L)
    (hs : K ⊆ L) (hn : NoLocal T K 6) (hv : v ∈ P) :
    ∃ d : Finset (Sym2 V), (∃ e f, e ≠ f ∧ d = {e,f} ∧ Opposed L e f) ∧
      ∀ u ∈ T, ∀ e ∈ u, e ∈ v → (∃ f ∈ u, f ∈ d) ∧ ∀ f ∈ d, TipTurn L e f := by
  have hh := h.hard_used_page hs hn hv
  obtain ⟨g,hg,hvg⟩ := mem_biUnion.mp hv
  have hgL := (mem_filter.mp hg).1
  obtain ⟨t,ht,hd⟩ : ∃ t ∈ T, ¬Disjoint t v := by
    by_contra! hno
    exact hh ⟨∅,by simp,fun u hu hh' => False.elim (hh' (hno u hu))⟩
  obtain ⟨a,ha,hav⟩ := not_disjoint_iff.mp hd
  obtain ⟨b,c,x,y,w,rfl,rfl,rfl,rfl⟩ := h.orient_spoke ht ha hgL hvg hav
  obtain ⟨z,r,s,hq,hrs,hall⟩ := h.successor hs hn hgL ht
  have hxy := h.tip_ne hgL ht
  have hne : s(x,r) ≠ s(x,s) := by rw [Ne,Sym2.eq_iff]; grind only
  refine ⟨{s(x,r),s(x,s)},⟨_,_,hne,rfl,opposed_of_book hq⟩,?_⟩
  intro u hu e he hev
  have hnc := disjoint_left.mp (mem_residual.mp hu).2.1.disjoint_core he
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at hev
  have he' := hev.resolve_left (fun heq => hnc (heq ▸ edge_base hgL))
  have htip : TipAt L e x := by
    rcases he' with rfl | rfl
    · rw [Sym2.eq_swap]
      exact h.feasible.tipAt hgL hxy
    · rw [Sym2.eq_swap]
      exact h.feasible.tipAt (book_swap hgL) hxy
  constructor
  · have hj : s(b,x) ∈ u ∨ s(c,x) ∈ u := by
      rcases he' with rfl | rfl
      · exact .inl he
      · exact .inr he
    rcases hall u hu hj with hr | hs'
    · exact ⟨_,hr,by simp⟩
    · exact ⟨_,hs',by simp⟩
  · intro f hf
    rw [mem_insert,mem_singleton] at hf
    rcases hf with rfl | rfl
    · have hrx := (tri_distinct ((h.feasible.valid _ hq).subset
        (by simp : tri x z r ∈ _))).2.2
      refine ⟨x,r,htip,?_,rfl,hrx.symm⟩
      rw [Sym2.eq_swap]
      exact h.feasible.tipAt hq hrs
    · have hsx := (tri_distinct ((h.feasible.valid _ hq).subset
        (by simp : tri x z s ∈ _))).2.2
      refine ⟨x,s,htip,?_,rfl,hsx.symm⟩
      rw [Sym2.eq_swap]
      exact h.feasible.tipAt (show {tri x z s,tri x z r} ∈ L by rwa [pair_comm]) hrs.symm

/-- The directed map exists on the whole active family. -/
theorem IsOptimal.page_map (h : IsOptimal (triangles G) L)
    (hs : K ⊆ L) (hn : NoLocal T K 6) : Nonempty (PageMap (triangles G) L K) := by
  classical
  choose! d hd hnext using fun v hv => h.next_spokes hs hn (v := v) hv
  refine ⟨⟨h,triangles_triple G,hs,fun _ hv => h.hard_used_page hs hn hv,d,hd,?_⟩⟩
  intro u hu
  have ht := (triangles_triple G) _ (mem_residual.mp hu).1
  refine cyclic_triple ht (Follows P d) ?_ ?_
  · intro a ha
    obtain ⟨g,hg,hag⟩ := mem_biUnion.mp ((mem_residual.mp hu).2.2 ha)
    obtain ⟨v,hv,hav⟩ := mem_biUnion.mp hag
    have hgv : g ∈ touched L ((T).biUnion id) :=
      mem_filter.mpr ⟨hs hg,not_disjoint_iff.mpr ⟨a,mem_biUnion.mpr ⟨u,hu,ha⟩,hag⟩⟩
    have hv' : v ∈ P := mem_biUnion.mpr ⟨g,hgv,hv⟩
    obtain ⟨b,hb,hbd⟩ := (hnext v hv' u hu a ha hav).1
    exact ⟨b,hb,v,hv',hav,hbd⟩
  · rintro a ha b hb ⟨v,hv,hav,hbd⟩ ⟨w,hw,hbw,had⟩
    exact TipTurn.asymm h.feasible ((hnext v hv u hu a ha hav).2 b hbd)
      ((hnext w hw u hu b hb hbw).2 a had)

theorem IsOptimal.page_frame (h : IsOptimal (triangles G) L)
    (hs : K ⊆ L) (hn : NoLocal T K 6) (ht : t ∈ T) :
    Nonempty (PageFrame T K t) := by
  obtain ⟨D⟩ := h.page_map hs hn
  exact D.frame ht

end Tuza
