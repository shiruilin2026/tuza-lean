import Tuza.SpecialFrame
import Tuza.RemainderEdge

/-! # A triangle using a special base needs a second base (§7.1)

A spoke and a single edge in the third position admit the same proof.
After rotating the book, present the test triangle and the two selected
witnesses to the partner lemma together. Repeated partners are allowed.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H A : GroupFamily (Sym2 V)} {C : ColorPlan G F} {P : PageGroup (Sym2 V)}
    {x y z u v w a t q : V} {r s : Sym2 V}

/-- Distinct tips compatible with each other and obeying a prescribed
restriction on the allowed vertices. -/
def TipPair (C : ColorPlan G F) (x y z : V) (p : V → Prop) : Prop :=
  ∃ t q r s, C.OpenTip x z t r ∧ C.OpenTip y z q s ∧ t ≠ q ∧ C.Separate r s ∧ p t ∧ p q

theorem TipPair.mono {p p' : V → Prop} (h : C.TipPair x y z p) (hp : ∀ t, p t → p' t) :
    C.TipPair x y z p' := by
  obtain ⟨t,q,r,s,ht,hq,hne,hsep,ha,hb⟩ := h
  exact ⟨_,_,_,_,ht,hq,hne,hsep,hp _ ha,hp _ hb⟩

theorem TipPair.swap {p : V → Prop} (h : C.TipPair x y z p) : C.TipPair y x z p := by
  obtain ⟨t,q,r,s,ht,hq,hne,hsep,ha,hb⟩ := h
  exact ⟨_,_,_,_,hq,ht,hne.symm,hsep.flip,hb,ha⟩

namespace SpecialFrame
variable (J : C.SpecialFrame P u v w x y z)
include J

theorem missed_v (h : IsFeasible (triangles G) F)
    (hv : s(v,w) ∈ occupied (F \ C.B)) (ha : a = x ∨ a = y)
    (ht : C.OpenTip a z t r) (hh : z = w) : t ≠ v := by
  rintro rfl
  obtain ⟨_,hk⟩ := ht.classed
  apply C.tag_out h hk
  rcases ht.side with he|he
  · rw [he]
    rcases ha with rfl|rfl
    · exact J.toClosingSite.reverse.spoke_ordinary h
    · exact J.toClosingSite.swap.reverse.spoke_ordinary h
  · rw [he,hh,Sym2.eq_swap]
    exact hv

/-- When the third edge is a spoke or a single edge, two witnesses
suffice even when the third edge and a witness use the same group. -/
theorem nonbase (h : IsOptimal (triangles G) F)
    (hv : s(v,w) ∈ occupied (F \ C.B) \ bases (F \ C.B))
    (hp : C.TipPair x y z (fun t => z = w → t ≠ u)) : False := by
  obtain ⟨t,q,r,s,ht,hq,hne,hsep,ha,hb⟩ := hp
  obtain ⟨H,ho,hsub,hback,hr,hs⟩ := C.expose_separated h ht.classed hq.classed hsep
  obtain ⟨A,L⟩ := J.toClosingSite.rotate ho.feasible hsub
  have hv' := (mem_sdiff.mp hv).1
  have hd₁ := J.disjoint h.feasible (.inl rfl)
    (fun he => ⟨ha he,J.missed_v h.feasible hv' (.inl rfl) ht he⟩)
  have hd₂ := J.disjoint h.feasible (.inr rfl)
    (fun he => ⟨hb he,J.missed_v h.feasible hv' (.inr rfl) hq he⟩)
  have hd₃ := ht.separate_demands hq h.feasible J.single hne
  let Q := ({tri u v w,tri x z t,tri y z q} : Finset _)
  have hQ : IsPacking (triangles G) Q := by
    refine IsPacking.insert ?_ J.triangle (by simp [hd₁,hd₂])
    refine IsPacking.insert ?_ ht.triangle (by simpa using hd₃)
    exact (empty_packing _).insert hq.triangle (by simp)
  have neq {a b c d e f : V} (hd : Disjoint (tri a b c) (tri d e f)) :
      tri a b c ≠ tri d e f := fun heq =>
    disjoint_left.mp hd (tip_edge _ _ _) (heq ▸ tip_edge _ _ _)
  have hq3 : Q.card = 3 := by simp [Q,neq hd₁,neq hd₂,neq hd₃]
  refine ho.gain_witnesses (triangles_triple G) L.feasible hQ ?_
    (by rw [hq3,L.score_eq]) (by have := L.count; omega)
  intro U hU
  simp only [Q,mem_insert,mem_singleton] at hU
  rcases hU with rfl|rfl|rfl
  · have hnb : s(v,w) ∉ bases A := by
      intro hm
      have hout := J.toClosingSite.reverse.base_outside h.feasible
      have hn : s(v,w) ≠ s(x,y) := by
        simp only [Off] at hout
        simp only [Ne,Sym2.eq_iff]
        grind only
      exact C.retain_nonbase ho.feasible hsub (Subset.refl _) hv
        ((mem_insert.mp (L.bases_sub hm)).resolve_left hn)
    refine L.feasible.free_or_partner ?_ hnb
    intro e he heo
    rw [book_sides,mem_insert,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact False.elim (J.clear_base L heo)
    · exact False.elim (J.clear_exterior hback L heo)
    · rfl
  · exact J.toClosingSite.paid h.feasible ho.feasible hsub L (.inl rfl) ⟨_,ht,hr⟩
  · exact J.toClosingSite.paid h.feasible ho.feasible hsub L (.inr rfl) ⟨_,hq,hs⟩

/-- One disjoint witness suffices when the third edge can be exposed. -/
theorem free (h : IsOptimal (triangles G) F)
    (ho : IsOptimal (triangles G) H) (hsub : F \ C.B ⊆ H) (hback : occupied H ⊆ extended G F)
    (hv : s(v,w) ∉ occupied H) (ha : a = x ∨ a = y) (ht : C.FreedTip H a z t)
    (havoid : z = w → t ≠ u ∧ t ≠ v) : False := by
  obtain ⟨A,L⟩ := J.toClosingSite.rotate ho.feasible hsub
  have hp := (empty_packing _).insert J.triangle (by simp)
  have hw := J.toClosingSite.paid h.feasible ho.feasible hsub L ha ht
  obtain ⟨_,ht,_⟩ := ht
  have hq := (empty_packing _).insert ht.triangle (by simp)
  have hd : Disjoint (tri u v w) (occupied A) := by
    rw [book_sides,disjoint_insert_left,disjoint_insert_left,disjoint_singleton_left]
    exact ⟨J.clear_base L,J.clear_exterior hback L,fun hm => hv (L.support hm)⟩
  exact ho.gain_after_change (triangles_triple G) L.feasible hp hq
    (by simpa using J.disjoint h.feasible ha havoid) (by simpa using hd)
    (by simpa using hw) (by simp; have := L.score_eq; omega)
    (.inr (by simp; have := L.score_eq; omega))

/-- If the third edge is exterior, one of the selected tips also
avoids v. If it belongs to a block, v cannot be a basic tip. -/
theorem loose (h : IsOptimal (triangles G) F) (hv : s(v,w) ∉ occupied (F \ C.B))
    (hx : Two (C.HasBasicTip x z))
    (hp : C.TipPair x y z (fun t => z = w → t ≠ u)) : False := by
  by_cases hv' : s(v,w) ∈ extended G F
  · obtain ⟨k,hk⟩ := C.tag_of_unoccupied hv
    obtain ⟨H,ho,hsub,hback,hout⟩ := C.expose_tagged h hk
    obtain ⟨t,⟨r,ht⟩,hne⟩ := hx.avoid u
    refine J.free h ho hsub hback hout (.inl rfl)
      (t := t) ⟨_,ht.openTip,fun hm => ht.2.1 (hback hm)⟩ ?_
    intro he
    refine ⟨hne,?_⟩
    rintro rfl
    apply ht.2.1
    rcases ht.openTip.side with hh|hh
    · rw [hh]
      exact mem_union_left _ (in_old_support (J.toClosingSite.reverse.spoke_ordinary h.feasible))
    rw [hh,he,Sym2.eq_swap]
    exact hv'
  obtain ⟨t,q,r,s,ht,hq,hne,hsep,ha,hb⟩ := hp
  obtain ⟨H,ho,hsub,hback,hr,hs⟩ := C.expose_separated h ht.classed hq.classed hsep
  have hout : s(v,w) ∉ occupied H := fun hm => hv' (hback hm)
  by_cases htv : t = v
  · exact J.free h ho hsub hback hout (.inr rfl) ⟨_,hq,hs⟩
      (fun hh => ⟨hb hh,htv ▸ hne.symm⟩)
  exact J.free h ho hsub hback hout (.inl rfl) ⟨_,ht,hr⟩
    (fun hh => ⟨ha hh,htv⟩)

/-- The third edge is an ordinary base. -/
theorem second_base (h : IsOptimal (triangles G) F)
    (hx : Two (C.HasBasicTip x z)) (hp : C.TipPair x y z (fun t => z = w → t ≠ u)) :
    s(v,w) ∈ bases (F \ C.B) := by
  by_contra hn
  by_cases ho : s(v,w) ∈ occupied (F \ C.B)
  · exact J.nonbase h (mem_sdiff.mpr ⟨ho,hn⟩) hp
  exact J.loose h ho hx hp

end SpecialFrame
end Tuza.ColorPlan
