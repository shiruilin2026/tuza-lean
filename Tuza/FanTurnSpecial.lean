import Tuza.FanTurnSource

/-! # A reconfigured base and a special base are compatible (§10.1)

The stronger choice lemma from §7 gives two disjoint witnesses.
At least one avoids the new paired red.
-/
namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H A : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {P Q : PageGroup (Sym2 V)} {S T : Finset (Sym2 V)}
    {a x y u v w z : V} {e f r g : Sym2 V}

namespace ColorPlan.Twin
open Adjacent
variable {b j l t : V}
    (D : C.Twin P Q u v w x y z a b j) (h : IsOptimal (triangles G) F)
    (L : C.Switch (tri a b j) Q s(w,v) r)
include D h

theorem switch_pick (R : C.SpecialLists x y z) (r : Sym2 V) :
    ∃ l t k, C.Pick u w x y z l t k ∧ r ∉ tri l z t := by
  obtain ⟨t,q,k,m,X,Y,hne,_,ht,hq⟩ := D.left.choose_pair h R
  by_cases hh : r ∈ tri x z t
  · have hd := X.separate_demands Y h.feasible D.left.single hne
    exact ⟨_,_,_,⟨.inr rfl,Y,hq⟩,disjoint_left.mp hd hh⟩
  exact ⟨_,_,_,⟨.inl rfl,X,ht⟩,hh⟩

include L
theorem switch_pick_gain (hr : r ∉ tri u v w) (W : C.Pick u w x y z l t e)
    (hw : r ∉ tri l z t) : False := by
  obtain ⟨_,hk⟩ := W.witness.classed
  obtain ⟨H,ho,hsub,hback,he⟩ := C.expose_tagged h hk
  obtain ⟨A,K⟩ := L.reconfigure ho hsub hback
  obtain ⟨hp,hc⟩ := mem_filter.mp D.left.book
  have hpA : P ∈ books A := mem_filter.mpr ⟨K.keeps _ (hsub hp) (D.books_ne h.feasible)
    (by intro hh; simp [hh] at hc),hc⟩
  have hsA : {tri x y z} ∈ A := K.keeps _ (hsub (C.single_ordinary D.left.single))
    (by intro hh; have := L.turn.size; simp [← hh] at this) (by simpa using D.diff)
  obtain ⟨B,J⟩ := K.optimal.feasible.shift_special hsA hpA (by simp [tri]) D.left.closing
  have hfree : Disjoint (tri u v w) (occupied B) := by
    refine disjoint_left.mpr fun f hf hB => ?_
    have hA := J.support hB
    have hH := (mem_insert.mp (K.support hA)).resolve_left (fun heq => hr (heq ▸ hf))
    rw [book_sides,mem_insert,mem_insert,mem_singleton] at hf
    rcases hf with rfl|rfl|rfl
    · exact J.base _ D.left.base hB
    · exact D.left.exterior (hback hH)
    exact K.free (by rw [Sym2.eq_swap]; exact hA)
  have htri := W.witness.triangle
  have hd : e ∉ occupied A := by
    intro hm
    have hm' := (mem_insert.mp (K.support hm)).resolve_right he
    apply hw
    rw [← hm']
    obtain ⟨_,_,hh⟩ := W.witness.edge
    simp [hh]
  have hwit : C.FreedTip A l z t := ⟨e,W.witness,hd⟩
  have hl : s(l,z) ∈ tri x y z := by
    rcases W.side with rfl|rfl <;> simp [tri]
  have hn : s(l,z) ≠ s(x,y) := by
    have := tri_distinct ((h.feasible.valid _ D.left.single).subset (mem_singleton_self _))
    rw [ne_eq,Sym2.eq_iff]
    grind only
  have hxy : s(x,y) ∉ tri l z t := by
    have h0 := tri_distinct ((h.feasible.valid _ D.left.single).subset (mem_singleton_self _))
    have h1 := W.witness.off h.feasible D.left.single hl
    simp only [Off] at h1
    simp only [book_sides,mem_insert,mem_singleton,Sym2.eq_iff]
    grind only
  have hw' : Disjoint (tri l z t) (occupied B) ∨ HasPartner B (tri l z t) := by
    refine hwit.after_turn J.feasible J.support ?_ (J.demands _ hl hn)
    intro f hf hft hb
    have hA := (mem_insert.mp (J.bases_sub hb)).resolve_left (fun heq => hxy (heq ▸ hft))
    exact C.retain_nonbase ho.feasible hsub (Subset.refl _) hf
      ((mem_insert.mp (K.bases_sub hA)).resolve_left (fun heq => hw (heq ▸ hft)))
  have ht : IsPacking (triangles G) {tri u v w} :=
    (empty_packing _).insert D.left.triangle (by simp)
  have hw'' : IsPacking (triangles G) {tri l z t} :=
    (empty_packing _).insert htri (by simp)
  have hsc := J.score_eq
  refine K.optimal.gain_after_change (triangles_triple G) J.feasible ht hw''
    (by simpa using D.misses h.feasible W) (by simpa using hfree)
    (by simpa using hw') ?_ (.inr ?_) <;> simp only [card_singleton] <;> omega

theorem with_switch (R : C.SpecialLists x y z) (hr : r ∉ tri u v w) : False := by
  obtain ⟨l,t,k,W,hw⟩ := D.switch_pick h R r
  exact D.switch_pick_gain h L hr W hw

end ColorPlan.Twin
end Tuza
