import Tuza.SpecialOne

/-! # Witness selection for a special base (§7.1)

The list hypotheses separate the two uses of width. At the shorter
demand there are two options, a base contact, or the paired tip of a
fan. Across both demands there are three tips unless both have base
contacts. The exceptional case needs no tip deletion.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {P : PageGroup (Sym2 V)}
    {x y z u v w a t q : V} {r s k : Sym2 V} {p : V → Prop}

/-- The combined list of nonbase tips at the two demands. -/
def JoinedTip (C : ColorPlan G F) (x y z t : V) : Prop :=
  C.OpenOption x z t ∨ C.OpenOption y z t

/-- The properties of the strong and fan lists used for special bases.
The first demand is chosen to be a long demand. -/
structure SpecialLists (C : ColorPlan G F) (x y z : V) : Prop where
  first : Two (C.HasBasicTip x z)
  second : (∃ t, C.HasBasicTip y z t) ∨ C.ReservedFirst y x z
  options : Two (C.OpenOption y z) ∨ (∃ k, C.BaseKey s(y,z) k) ∨
    (Three (C.HasBasicTip x z) ∧ ∃ t, C.HasBasicTip y z t ∧ C.HasBasicTip y x t)
  width : Three (C.JoinedTip x y z) ∨
    ((∃ k, C.BaseKey s(x,z) k) ∧ (∃ k, C.BaseKey s(y,z) k) ∧ Two (C.HasBasicTip y z))

theorem HasBasicTip.pair_right (ht : C.HasBasicTip x z t) (hq : C.OpenOption y z q)
    (hne : t ≠ q) (ha : p t) (hb : p q) : C.TipPair x y z p := by
  obtain ⟨r,hr⟩ := ht
  obtain ⟨s,hs⟩ := hq
  exact ⟨_,_,_,_,hr.openTip,hs,hne,.of_out hr.2.1,ha,hb⟩

/-- A tip basic on one demand remains basic on any other demand
where it is available without a base. -/
theorem HasBasicTip.transfer (ht : C.HasBasicTip x z t) (hq : C.OpenOption y z t)
    (h : IsOptimal (triangles G) F) (hs : {tri x y z} ∈ F) : C.HasBasicTip y z t := by
  obtain ⟨r,hr⟩ := ht
  obtain ⟨s,hs'⟩ := hq
  obtain ⟨k,hk⟩ := hs'.classed
  obtain ⟨f,_,he⟩ := hr.openTip.edge
  obtain ⟨g,_,he'⟩ := hs'.edge
  have hm := hr.openTip.ends he
  have hn := hs'.ends he'
  have heq := (C.same_tip_tag h hs (tip_edge _ _ _) (by simp [tri] : s(y,z) ∈ tri x y z)
    (he ▸ hr.1) (he' ▸ hs'.triangle) (a := r) (.inl ⟨hr.2.1,rfl⟩) hk hm.1 hm.2 hn.1 hn.2).1
  exact ⟨s,hs'.triangle,heq ▸ hr.2.1,hs'.edge⟩

theorem ClosingSite.ordinary_spoke (J : C.ClosingSite P u v x y z)
    (h : IsFeasible (triangles G) F) : C.OrdinarySpoke s(x,u) := by
  obtain ⟨hp,hpc⟩ := mem_filter.mp J.book
  have hxu : s(x,u) ∈ support P := by rw [Sym2.eq_swap]; exact J.spoke h
  refine ⟨_,J.book,hxu,?_⟩
  intro hm
  obtain ⟨i,hi,hfi⟩ := mem_biUnion.mp hm
  obtain rfl := h.owner (mem_sdiff.mp hi).1 (mem_sdiff.mp hp).1 (fixed_subset _ hfi) hxu
  have hc := (h.valid _ (mem_sdiff.mp hp).1).fixed_card (triangles_triple G)
  rw [ite_eq_left hpc] at hc
  have heq := card_le_one.mp (by omega : (fixedEdges i).card ≤ 1) _ hfi _ J.base
  have hv := J.reverse.base_outside h
  have hu := J.base_outside h
  simp only [Off] at hv hu
  rw [Sym2.eq_iff] at heq
  grind only

namespace SpecialFrame
variable (J : C.SpecialFrame P u v w x y z)
include J

/-- When the third vertex is z, both demands have basic spoke
witnesses with common tip u. -/
theorem extra_tip (h : IsFeasible (triangles G) F) (hw : z = w) :
    C.BasicTipKey x z u s(z,u) := by
  have hu := J.toClosingSite.ordinary_spoke h
  have hxu := h.support_edge (mem_sdiff.mp (mem_filter.mp J.book).1).1
    (J.toClosingSite.spoke h)
  have hxz := triangle_subset_edges G ((h.valid _ J.single).subset (mem_singleton_self _))
    (tip_edge _ _ _)
  have huz := triangle_subset_edges G J.triangle (tip_edge _ _ _)
  rw [← hw] at huz
  exact ⟨triangle_mem G hxz (show G.Adj u z from huz).symm hxu,
    by rw [hw,Sym2.eq_swap]; exact J.exterior,_,hu.nonbase,book_sides _ _ _⟩

theorem extra_no_base (h : IsOptimal (triangles G) F)
    (hw : z = w) (hb : ∃ k, C.BaseKey s(y,z) k) : False := by
  obtain ⟨l,hl⟩ := hb
  have hx := J.extra_tip h.feasible hw
  have hy := J.swap.extra_tip h.feasible hw
  have he : s(y,z) ∈ tri x y z := by simp [tri]
  refine C.basic_not_base h J.single he hy.basic ?_
  have hxy := (tri_distinct ((h.feasible.valid _ J.single).subset (mem_singleton_self _))).1
  have hn : s(y,z) ≠ s(x,z) := by simp only [Ne,Sym2.eq_iff]; grind only
  obtain ⟨f,d,r,hcall,htag,hred,ht⟩ := hl
  have hu := J.toClosingSite.ordinary_spoke h.feasible
  have hne : s(x,u) ∉ core (F \ C.B) := by obtain ⟨_,_,_,hn⟩ := hu; exact hn
  have heq := C.base_spoke_class h J.single he (tip_edge _ _ _) hn ht hx.1 rfl
    (book_sides _ _ _) hcall hred htag (l' := s(z,u)) (.inl ⟨hx.2.1,rfl⟩)
    (mem_sdiff.mp hu.nonbase).1 hne
  exact ⟨_,_,_,hcall,heq ▸ htag,hred,ht⟩

/-- A paired fan tip cannot equal the deleted tip u. -/
theorem fan_tip_ne (h : IsOptimal (triangles G) F)
    (ht : C.HasBasicTip y z t) (ht' : C.HasBasicTip y x t) : t ≠ u := by
  rintro rfl
  obtain ⟨_,hk⟩ := ht'
  obtain ⟨_,hl⟩ := ht
  have heq := (hk.fan hl h (by rw [tri_swap]; exact J.single)).1
  exact hk.2.1 (heq.symm ▸ mem_union_left _ (in_old_support
    (J.toClosingSite.swap.spoke_ordinary h.feasible)))

/-- The two witnesses can be chosen with separate tags, including
after discarding u in the case w = z. -/
theorem choose_pair (h : IsOptimal (triangles G) F) (L : C.SpecialLists x y z) :
    C.TipPair x y z (fun t => z = w → t ≠ u) := by
  by_cases hw : z = w
  case neg =>
    have hy : ∃ q, C.OpenOption y z q := by
      rcases L.second with ⟨q,hq⟩|hr
      · exact ⟨_,hq.option⟩
      obtain ⟨q,_,_,_,hq,_⟩ := hr.options h.feasible
      exact ⟨q,_,hq⟩
    obtain ⟨q,hq⟩ := hy
    obtain ⟨t,ht,hne⟩ := L.first.avoid q
    exact ht.pair_right hq hne (fun hh => False.elim (hw hh)) (fun hh => False.elim (hw hh))
  have hnb := J.extra_no_base h hw
  rcases L.options with hy|hb|⟨hx,t,ht,ht'⟩
  · obtain ⟨q,hq,hqu⟩ := hy.avoid u
    obtain ⟨t,ht,htu⟩ := L.first.avoid u
    by_cases hn : t = q
    case neg => exact ht.pair_right hq hn (fun _ => htu) (fun _ => hqu)
    subst q
    have hwidth := L.width.resolve_right (fun hb => hnb hb.2.1)
    obtain ⟨a,ha,hau,hat⟩ := hwidth.avoid u t
    rcases ha with hx|hy
    · have ht' := ht.transfer hq h J.single
      exact (ht'.pair_right hx hat.symm (p := fun b => z = w → b ≠ u)
        (fun _ => htu) (fun _ => hau)).swap
    exact ht.pair_right hy hat.symm (fun _ => htu) (fun _ => hau)
  · exact False.elim (hnb hb)
  · obtain ⟨q,hq,hqu,hqt⟩ := hx.avoid u t
    exact hq.pair_right ht.option hqt (fun _ => hqu) (fun _ => J.fan_tip_ne h ht ht')

theorem other_ordinary_base (h : IsOptimal (triangles G) F) (L : C.SpecialLists x y z) :
    s(v,w) ∈ bases (F \ C.B) :=
  J.second_base h L.first (J.choose_pair h L)

end SpecialFrame
end Tuza.ColorPlan
