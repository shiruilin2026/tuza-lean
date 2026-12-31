import Tuza.Independent

/-! # Compatibility is the same-page condition of §6.1 -/
namespace Tuza
open Finset Sym2

section General
variable {E : Type*} [DecidableEq E] {H : Finset (Finset E)}
  {F : GroupFamily E} {X Y : Finset E}

private theorem two_page_choice {u v : Finset E} (hx : Disjoint X u) (hy : Disjoint Y v)
    (hpage : ∀ e ∈ X, ∀ f ∈ Y, e ∈ support {u,v} → f ∈ support {u,v} →
      ∃ p ∈ ({u,v} : PageGroup E), e ∈ p ∧ f ∈ p) :
    ∃ p ∈ ({u,v} : PageGroup E), Disjoint (X ∪ Y) p := by
  by_cases h : Disjoint Y u
  · exact ⟨u,by simp,disjoint_union_left.mpr ⟨hx,h⟩⟩
  by_cases h' : Disjoint X v
  · exact ⟨v,by simp,disjoint_union_left.mpr ⟨h',hy⟩⟩
  obtain ⟨e,he,hev⟩ := not_disjoint_iff.mp h'
  obtain ⟨f,hf,hfu⟩ := not_disjoint_iff.mp h
  obtain ⟨p,hp,hep,hfp⟩ := hpage _ he _ hf (by simp [hev]) (by simp [hfu])
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl
  · exact False.elim (disjoint_left.mp hx he hep)
  · exact False.elim (disjoint_left.mp hy hf hfp)

/-- Two separately avoidable sets of requests can be avoided together
exactly when every pair of requests in a common book lies on one page. -/
theorem IsFeasible.avoid_union_iff (h : IsFeasible H F)
    (hx : Avoidable F X) (hy : Avoidable F Y) :
    Avoidable F (X ∪ Y) ↔
      ∀ b ∈ books F, ∀ e ∈ X, ∀ f ∈ Y, e ∈ support b → f ∈ support b →
        ∃ p ∈ b, e ∈ p ∧ f ∈ p := by
  constructor
  · intro hav b hb e he f hf heb hfb
    obtain ⟨hb,hc⟩ := mem_filter.mp hb
    obtain ⟨u,v,_,rfl⟩ := card_eq_two.mp hc
    obtain ⟨p,hp,hd⟩ := hav _ hb
    have hen := disjoint_left.mp hd (mem_union_left _ he)
    have hfn := disjoint_left.mp hd (mem_union_right _ hf)
    rw [support_pair,mem_union] at heb hfb
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact ⟨v,by simp,heb.resolve_left hen,hfb.resolve_left hfn⟩
    · exact ⟨u,by simp,heb.resolve_right hen,hfb.resolve_right hfn⟩
  intro hpage b hb
  obtain ⟨p,hp,hp'⟩ := hx _ hb
  obtain ⟨q,hq,hq'⟩ := hy _ hb
  by_cases heq : p = q
  · exact ⟨p,hp,disjoint_union_left.mpr ⟨hp',heq.symm ▸ hq'⟩⟩
  have hc : b.card = 2 := by
    rcases h.valid _ hb with ⟨u,_,rfl⟩|⟨u,_,v,_,hn,_,rfl⟩
    · exact False.elim (heq ((mem_singleton.mp hp).trans (mem_singleton.mp hq).symm))
    · exact card_pair hn
  have he : ({p,q} : PageGroup E) = b :=
    eq_of_subset_of_card_le (insert_subset hp (singleton_subset_iff.mpr hq)) (by rw [hc,card_pair heq])
  subst b
  exact two_page_choice hp' hq' (hpage _ (mem_filter.mpr ⟨hb,hc⟩))

end General

namespace ColorPlan
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R U : Finset (Sym2 V)} {m n : Sym2 V}

/-- The two spokes in one ordinary choice use different books. -/
theorem Regular.avoidable (L : C.Regular S m R) (h : IsFeasible (triangles G) F) :
    Avoidable (F \ C.B) (R.erase m) := by
  obtain ⟨x,y,d,i,j,rfl,rfl,hc⟩ := L.choice
  have hO := h.mono (show F \ C.B ⊆ F from sdiff_subset)
  have hs : (tri x y d).erase s(x,y) ⊆ ({s(x,d),s(y,d)} : Finset _) := by
    intro a ha
    obtain ⟨hn,hm⟩ := mem_erase.mp ha
    rw [book_sides,mem_insert] at hm
    exact hm.resolve_left hn
  intro b hb
  by_cases he : b = i
  · subst b
    obtain ⟨u,hu,hdu⟩ := hO.avoid_noncore hc.first_spoke _ hb
    have hmiss : s(y,d) ∉ u := fun hm =>
      hc.diff (hO.owner hb (mem_filter.mp hc.right).1 (subset_support hu hm) hc.second)
    refine ⟨u,hu,Disjoint.mono_left hs ?_⟩
    exact disjoint_insert_left.mpr ⟨disjoint_singleton_left.mp hdu,disjoint_singleton_left.mpr hmiss⟩
  obtain ⟨u,hu,hdu⟩ := hO.avoid_noncore hc.second_spoke _ hb
  have hmiss : s(x,d) ∉ u := fun hm =>
    he (hO.owner hb (mem_filter.mp hc.left).1 (subset_support hu hm) hc.first)
  exact ⟨u,hu,(disjoint_insert_left.mpr ⟨hmiss,hdu⟩).mono_left hs⟩

/-- The definition of compatibility is equivalent to distinct spokes
and the literal same-page condition for every shared book. -/
theorem compatible_iff (C : ColorPlan G F) (h : IsFeasible (triangles G) F)
    (L : C.Regular S m R) (M : C.Regular T n U) :
    C.Compatible m n R U ↔ Disjoint (R.erase m) (U.erase n) ∧
      ∀ b ∈ books (F \ C.B), ∀ e ∈ R.erase m, ∀ f ∈ U.erase n,
        e ∈ support b → f ∈ support b → ∃ p ∈ b, e ∈ p ∧ f ∈ p := by
  exact and_congr_right' ((h.mono sdiff_subset).avoid_union_iff (L.avoidable h) (M.avoidable h))

end ColorPlan
end Tuza
