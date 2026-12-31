import Tuza.OppositeGeometry

/-! # Ordinary choices and opposite demands (Lemma 6.1)

All tagged loose edges are allowed, including block inputs. The first
assertion needs no lower bound on the lists. For the second it suffices
that one other class is available on the opposite demand and that the
chosen class does not occur on the unused edge.
-/
namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F H : GroupFamily (Sym2 V)} {x y z d u v : V}
  {i j : PageGroup (Sym2 V)} {f g r t k l : Sym2 V}

variable (C : ColorPlan G F) (h : IsOptimal (triangles G) F)
  (hs : {tri x y z} ∈ F) (R : C.OrdinaryChoice x y d i j)
  (ht : {s(x,z),f,r} ∈ triangles G) (hu : {s(y,z),g,t} ∈ triangles G)
  (hf : C.OrdinarySpoke f)
  (hg : g ∈ occupied (F \ C.B) \ bases (F \ C.B)) (hr : C.Tag r k) (ht' : C.Tag t l)

include h hs R ht hu hf hr ht' in
private theorem choice_blocked
    (ho : IsOptimal (triangles G) H) (hsub : F \ C.B ⊆ H)
    (hrH : r ∉ occupied H) (htH : t ∉ occupied H)
    (hdis : Disjoint ({s(x,z),f,r} : Finset _) {s(y,z),g,t})
    (hpartner : HasPartner (H \ {{tri x y z}}) {s(y,z),g,t})
    (hfx : f ≠ s(x,d)) (hfy : f ≠ s(y,d)) (hgx : g ≠ s(x,d)) (hgy : g ≠ s(y,d)) :
    (f ∈ support i ∧ ∀ p ∈ i, f ∈ p ∨ s(x,d) ∈ p) ∨
    (f ∈ support j ∧ ∀ p ∈ j, f ∈ p ∨ s(y,d) ∈ p) := by
  have hsH := hsub (C.single_ordinary hs)
  have hi : i ∈ books H := mem_filter.mpr ⟨hsub (mem_filter.mp R.left).1,(mem_filter.mp R.left).2⟩
  have hj : j ∈ books H := mem_filter.mpr ⟨hsub (mem_filter.mp R.right).1,(mem_filter.mp R.right).2⟩
  have ha : C.OrdinarySpoke s(x,d) := ⟨_,R.left,R.first,R.first_spoke⟩
  have hb : C.OrdinarySpoke s(y,d) := ⟨_,R.right,R.second,R.second_spoke⟩
  have hxn := ha.off_core ho.feasible hsub
  have hyn := hb.off_core ho.feasible hsub
  have hfn := hf.off_core ho.feasible hsub
  have hxy : s(x,y) ∈ tri x y z := by simp [tri]
  have hxz : s(x,z) ∈ tri x y z := tip_edge _ _ _
  have hyz : s(y,z) ∈ tri x y z := by simp [tri]
  have hfS := C.tagged_partner_out h.feasible hs hxz ht hr
  have hgS := C.tagged_partner_out h.feasible hs hyz hu ht'
  have hxo := support_subset_occupied (mem_filter.mp hi).1 R.first
  have hyo := support_subset_occupied (mem_filter.mp hj).1 R.second
  have hxyO := IsFeasible.single_sub hsH hxy
  have hxc : s(x,z) ∈ core H := mem_biUnion.mpr ⟨_,hsH,by simpa using hxz⟩
  have hyc : s(y,z) ∈ core H := mem_biUnion.mpr ⟨_,hsH,by simpa using hyz⟩
  obtain ⟨_,hyz',hzx⟩ := tri_distinct ((h.feasible.valid _ hs).subset (mem_singleton_self _))
  have h₁ : s(x,z) ≠ s(x,y) := by simp only [Ne,Sym2.eq_iff]; grind only
  have h₂ : s(y,z) ≠ s(x,y) := by simp only [Ne,Sym2.eq_iff]; grind only
  have hrt : Disjoint (tri x y d) ({s(x,z),f,r} : Finset _) := by
    refine disjoint_left.mpr fun e he he' => ?_
    simp only [book_sides,mem_insert,mem_singleton] at he he'
    grind only
  have hru : Disjoint (tri x y d) ({s(y,z),g,t} : Finset _) := by
    refine disjoint_left.mpr fun e he he' => ?_
    simp only [book_sides,mem_insert,mem_singleton] at he he'
    grind only
  have hbad : ¬ Avoidable H {f,s(x,d),s(y,d)} := by
    have hq := (empty_packing _).insert hu (by simp)
    refine ho.opposite_trade (triangles_triple G) hsH R.triangle ht hrt hq
      (by simpa using disjoint_union_left.mpr ⟨hru,hdis⟩)
      (by simpa using hpartner) ?_ ?_
    · intro e he heo
      simp only [book_sides,mem_union,mem_insert,mem_singleton] at he ⊢
      grind only
    · exact lt_of_le_of_lt card_le_three (by simp)
  obtain ⟨b,_,hfb,hcase⟩ :=
    ho.feasible.rigid_blocker hfn hxn hyn hi hj R.diff R.first R.second hbad
  rcases hcase with ⟨rfl,hall⟩|⟨rfl,hall⟩
  · exact .inl ⟨hfb,hall⟩
  · exact .inr ⟨hfb,hall⟩

include h hs R ht hu hf hg hr ht' in
/-- If the other class differs, the other witness cannot use a spoke,
and the first spoke must conflict with one of the two choice spokes. -/
theorem opposite_forced (hkl : k ≠ l) :
    ¬ C.OrdinarySpoke g ∧
      (f = s(x,d) ∨ f = s(y,d) ∨
        (f ∈ support i ∧ ∀ p ∈ i, f ∈ p ∨ s(x,d) ∈ p) ∨
        (f ∈ support j ∧ ∀ p ∈ j, f ∈ p ∨ s(y,d) ∈ p)) := by
  have hxy := (tri_distinct ((h.feasible.valid _ hs).subset (mem_singleton_self _))).1
  have hne : s(x,z) ≠ s(y,z) := by simp only [Ne,Sym2.eq_iff]; grind only
  obtain ⟨H,ho,hsub,hrH,htH,hdis,hpartner⟩ := C.expose_opposite h hs (tip_edge _ _ _)
    (by simp [tri]) hne ht hu hf.nonbase hg hr ht' hkl
  have forced := C.choice_blocked h hs R ht hu hf hr ht' ho hsub hrH htH hdis hpartner
  have hn : ¬ C.OrdinarySpoke g := by
    intro hg'
    have hfc := hf.off_core ho.feasible hsub
    obtain ⟨b,hb,hfb,_⟩ := hf
    have hgb := ho.same_spoke_book (triangles_triple G) (hsub (C.single_ordinary hs))
      (tip_edge _ _ _) (by simp [tri]) ht hu hdis hrH htH
      hfc
      (hg'.off_core ho.feasible hsub) (hsub (mem_filter.mp hb).1) hfb
    have hbi := C.common_book_ne_choice h.feasible hs R ht hu hr hfb hgb
    have hbj := C.common_book_ne_choice h.feasible
      (show {tri y x z} ∈ F by rwa [tri_swap]) R.swap hu ht ht' hgb hfb
    have hfo := h.feasible.mono (show F \ C.B ⊆ F from sdiff_subset)
    have hdi := hfo.disjoint (mem_filter.mp hb).1 (mem_filter.mp R.left).1 hbi
    have hdj := hfo.disjoint (mem_filter.mp hb).1 (mem_filter.mp R.right).1 hbj
    have blocked := forced
      (fun heq => disjoint_left.mp hdi hfb (heq.symm ▸ R.first))
      (fun heq => disjoint_left.mp hdj hfb (heq.symm ▸ R.second))
      (fun heq => disjoint_left.mp hdi hgb (heq.symm ▸ R.first))
      (fun heq => disjoint_left.mp hdj hgb (heq.symm ▸ R.second))
    exact blocked.elim (fun h' => disjoint_left.mp hdi hfb h'.1)
      (fun h' => disjoint_left.mp hdj hfb h'.1)
  refine ⟨hn,?_⟩
  by_cases hfx : f = s(x,d)
  · exact .inl hfx
  by_cases hfy : f = s(y,d)
  · exact .inr (.inl hfy)
  refine .inr (.inr (forced hfx hfy ?_ ?_))
  · rintro rfl
    exact hn ⟨_,R.left,R.first,R.first_spoke⟩
  · rintro rfl
    exact hn ⟨_,R.right,R.second,R.second_spoke⟩

include h hs R ht hu hf hr ht' in
/-- Lemma 6.1(1). Two spoke witnesses on opposite demands must
have the same class, even when their tags are unmarked block inputs. -/
theorem opposite_classes (hg' : C.OrdinarySpoke g) : k = l := by
  by_contra hkl
  exact (C.opposite_forced h hs R ht hu hf hg'.nonbase hr ht' hkl).1 hg'

include h hs R ht hf hr in
/-- Lemma 6.1(2). The spoke is at x and is either the choice spoke or
a spoke on the opposite page of its book. -/
theorem opposite_spoke_of_class (hother : ∃ l, C.LooseKey s(y,z) l ∧ l ≠ k)
    (hn : ∀ g, C.OrdinarySpoke g → ∀ t, C.Tag t k → {s(x,y),g,t} ∉ triangles G) :
    x ∈ f ∧ f ∈ support i ∧ (f = s(x,d) ∨ ∀ p ∈ i, f ∈ p ∨ s(x,d) ∈ p) := by
  obtain ⟨l,⟨g,hg,t,ht',hu⟩,hl⟩ := hother
  have hm := (C.opposite_forced h hs R ht hu hf hg hr ht' hl.symm).2
  have hnj : f ∉ support j := by
    intro hfj
    obtain ⟨g,hg,t,htt,hu⟩ := C.right_book_spoke h.feasible hs R ht hr hfj
    exact hn g hg t htt hu
  have hleft : f ∈ support i ∧ (f = s(x,d) ∨ ∀ p ∈ i, f ∈ p ∨ s(x,d) ∈ p) := by
    rcases hm with he|he|⟨hfi,hall⟩|⟨hfj,_⟩
    · exact ⟨he.symm ▸ R.first,.inl he⟩
    · exact False.elim (hnj (he.symm ▸ R.second))
    · exact ⟨hfi,.inr hall⟩
    · exact False.elim (hnj hfj)
  have hx : OnGroup i x := ⟨_,R.first,by simp⟩
  exact ⟨((C.spoke_position h.feasible hs (tip_edge _ _ _) ht hr R.left hleft.1).resolve_right
    (fun h' => h'.2 hx)).1,hleft⟩

include h hs R ht hf hr in
/-- The two-list formulation for an unused edge. -/
theorem opposite_spoke (hother : Two (C.LooseKey s(y,z))) (hn : ¬ C.LooseKey s(x,y) k) :
    x ∈ f ∧ f ∈ support i ∧ (f = s(x,d) ∨ ∀ p ∈ i, f ∈ p ∨ s(x,d) ∈ p) :=
  C.opposite_spoke_of_class h hs R ht hf hr (hother.avoid k)
    (fun g hg t htt hu => hn ⟨g,hg.nonbase,t,htt,hu⟩)

include h hs R ht hf hr in
/-- For an omitted edge, the exclusion of a spoke on it follows
from the omitted set conditions, even in the latent case. -/
theorem omitted_opposite_spoke {E : Finset (Sym2 V)}
    (hinj : C.DistinctInputs) (L : C.OmittedSet E) (he : s(x,y) ∈ E)
    (hother : Two (C.LooseKey s(y,z))) :
    x ∈ f ∧ f ∈ support i ∧ (f = s(x,d) ∨ ∀ p ∈ i, f ∈ p ∨ s(x,d) ∈ p) := by
  refine C.opposite_spoke_of_class h hs R ht hf hr (hother.avoid k) ?_
  intro g hg t htt hu
  obtain ⟨b,hb,hgb,hgn⟩ := hg
  exact L.not_loose h hinj he (.inr ⟨support_subset_occupied (mem_filter.mp hb).1 hgb,hgn⟩) hu htt

include h hs R hf in
/-- The exterior keys themselves agree, so basic spoke witnesses
on the two demands have the same tip. -/
theorem opposite_basic_tip (hg' : C.OrdinarySpoke g)
    (ha : C.BasicTipKey x z u r) (hb : C.BasicTipKey y z v t)
    (hA : tri x z u = {s(x,z),f,r}) (hB : tri y z v = {s(y,z),g,t}) :
    r = t ∧ u = v := by
  have hr' : C.Tag r r := .inl ⟨ha.2.1,rfl⟩
  have ht'' : C.Tag t t := .inl ⟨hb.2.1,rfl⟩
  have h₁ := ha.1
  have h₂ := hb.1
  rw [hA] at h₁
  rw [hB] at h₂
  obtain rfl := C.opposite_classes h hs R h₁ h₂ hf hr' ht'' hg'
  have hu := ha.openTip.ends hA
  have hv := hb.openTip.ends hB
  exact ⟨rfl,C.tagged_tip_unique h.feasible hs (tip_edge _ _ _) (by simp [tri])
    h₁ h₂ hr' hu.1 hu.2 hv.1 hv.2⟩

end Tuza.ColorPlan
