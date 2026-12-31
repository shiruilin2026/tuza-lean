import Tuza.ShortRequests
import Tuza.OptionLengths

/-! # Three singleton basic lists (§21)

The two short lists share one exterior key. Growth on a short list
is possible only at the long list's key, and only as a base contact.
There is at most one further long contact once a short list grows. -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Finset (Sym2 V)}
  {e f g r t k : Sym2 V}

/-- A short demand whose paired-red contact has a singleton basic list. -/
def OneBasic (C : ColorPlan G F) (e r : Sym2 V) := C.basicKeys e = {r}

theorem OneBasic.iff (A : C.OneBasic e r) : C.BasicKey e k ↔ k = r := by
  rw [← mem_basicKeys, A, mem_singleton]

theorem OneBasic.basic (A : C.OneBasic e r) : C.BasicKey e r := A.iff.mpr rfl

theorem OneBasic.of_card (hs : {S} ∈ F) (he : e ∈ S)
    (h : (C.basicTriangles e).card = 1) : ∃ r, C.OneBasic e r :=
  card_eq_one.mp (by rw [C.card_basicKeys hs he]; exact h)

theorem OneBasic.only (A : C.OneBasic e r) (ht : T ∈ C.basicTriangles e) :
    ∃ p ∈ occupied (F \ C.B) \ bases (F \ C.B), T = {e, p, r} := by
  obtain ⟨ht, p, hp, q, hq, rfl⟩ := C.mem_basicTriangles.mp ht
  obtain rfl := A.iff.mp (show C.BasicKey e q from ⟨hq, p, hp, ht⟩)
  exact ⟨p, hp, rfl⟩

structure TripleOne (C : ColorPlan G F) (S : Finset (Sym2 V)) (e f g r t : Sym2 V) : Prop where
  single : {S} ∈ F
  long : e ∈ S
  left : f ∈ S
  right : g ∈ S
  ef : e ≠ f
  eg : e ≠ g
  fg : f ≠ g
  mid : C.OneBasic e t
  first : C.OneBasic f r
  second : C.OneBasic g r

namespace TripleOne

theorem of_counts (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S)
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (ce : (C.basicTriangles e).card = 1) (cf : (C.basicTriangles f).card = 1)
    (cg : (C.basicTriangles g).card = 1) :
    ∃ r t, C.TripleOne S e f g r t ∨ C.TripleOne S f e g r t ∨ C.TripleOne S g e f r t := by
  obtain ⟨a, ha⟩ := OneBasic.of_card hs he ce
  obtain ⟨b, hb⟩ := OneBasic.of_card hs hf cf
  obtain ⟨c, hc⟩ := OneBasic.of_card hs hg cg
  by_cases hab : a = b
  · subst b
    exact ⟨a, c, .inr (.inr ⟨hs, hg, he, hf, heg.symm, hfg.symm, hef, hc, ha, hb⟩)⟩
  by_cases hac : a = c
  · subst c
    exact ⟨a, b, .inr (.inl ⟨hs, hf, he, hg, hef.symm, hfg, heg, hb, ha, hc⟩)⟩
  have heq : b = c := by
    by_contra hbc
    exact C.no_list_triple h hs he hf hg hef heg hfg ha.basic.plain hb.basic.plain
      hc.basic.any hab hac hbc
  subst c
  exact ⟨b, a, .inl ⟨hs, he, hf, hg, hef, heg, hfg, ha, hb, hc⟩⟩

variable (A : C.TripleOne S e f g r t) (h : IsOptimal (triangles G) F)
    (hinj : C.DistinctInputs)

include A

theorem swap : C.TripleOne S e g f r t :=
  ⟨A.single, A.long, A.right, A.left, A.eg, A.ef, A.fg.symm, A.mid, A.second, A.first⟩

include h

theorem distinct : r ≠ t := by
  intro he
  subst t
  exact C.exterior_pair h A.single A.long A.left A.right A.ef A.eg A.fg
    A.mid.basic.any A.first.basic.any A.second.basic.any A.first.basic.1

theorem short_key (hk : C.AnyKey f k) : k = r ∨ k = t := by
  by_contra! he
  exact C.no_list_triple h A.single A.long A.right A.left A.eg A.ef A.fg.symm
    A.mid.basic.plain A.second.basic.plain hk (A.distinct h).symm he.2.symm he.1.symm

theorem short_base (hk : C.BaseKey f k) : k = t :=
  (A.short_key h (.inr hk)).resolve_left fun hq =>
    C.basic_not_base h A.single A.left (A.first.iff.mpr hq) hk

theorem short_lists :
    C.fullTriangles f = C.basicTriangles f ∪ C.baseTriangles f ∧
      (C.baseTriangles f).card ≤ 1 := by
  constructor
  · ext T
    rw [C.mem_fullTriangles, mem_union, C.mem_basicTriangles, C.mem_baseTriangles]
    constructor
    · rintro ⟨ht, p, hp, q, hq, rfl⟩
      by_cases hb : p ∈ bases (F \ C.B)
      · obtain ⟨b, hb, hpb⟩ := mem_biUnion.mp hb
        have hl := C.released_base hb hp hpb
        obtain ⟨d, hd, _⟩ := C.input _ hl
        exact .inr ⟨ht, _, _, _, ⟨_, hl, hpb, hd⟩, hq, rfl⟩
      have hnb := mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1, hb⟩
      obtain ⟨k, hk⟩ := C.tag_of_red hq
      have hk' := A.short_key h (k := k) (.inl ⟨_, hnb, _, hk, ht⟩)
      have hout : k ∉ extended G F := hk'.elim
        (fun hx => hx.symm ▸ A.first.basic.1) (fun hx => hx.symm ▸ A.mid.basic.1)
      obtain rfl := C.exterior_tag hk hout
      exact .inl ⟨ht, _, hnb, _, hout, rfl⟩
    rintro (⟨ht, p, hp, q, hq, rfl⟩|⟨ht, p, d, q, hp, hq, rfl⟩)
    · exact ⟨ht, _, C.nonbase_blue hp, _, .inl hq, rfl⟩
    exact ⟨ht, _, hp.blue h.feasible, _, hq, rfl⟩
  rw [← C.card_baseKeys h A.single A.left]
  exact card_le_one.mpr fun _ hu _ hv =>
    (A.short_base h (C.mem_baseKeys.mp hu)).trans (A.short_base h (C.mem_baseKeys.mp hv)).symm

theorem no_other_growth (J : C.BaseKey f t) : C.fullTriangles g = C.basicTriangles g := by
  rw [(A.swap.short_lists h).1]
  have hn : C.baseTriangles g = ∅ := by
    by_contra hn
    obtain ⟨k, hk⟩ := base_triangles_nonempty (nonempty_iff_ne_empty.mpr hn)
    obtain rfl := A.swap.short_base h hk
    exact C.exterior_pair h A.single A.long A.left A.right A.ef A.eg A.fg
      A.mid.basic.any (.inr J) (.inr hk) A.mid.basic.1
  rw [hn, union_empty]

theorem long_key (hk : C.BaseKey e k) : k ≠ r ∧ k ≠ t :=
  ⟨fun he => C.exterior_pair h A.single A.long A.left A.right A.ef A.eg A.fg
    (he ▸ (show C.AnyKey e k from .inr hk)) A.first.basic.any A.second.basic.any
    A.first.basic.1,
    fun he => C.basic_not_base h A.single A.long (A.mid.iff.mpr he) hk⟩

theorem long_list (J : C.BaseKey f t) :
    C.fullTriangles e = C.basicTriangles e ∪ C.baseTriangles e := by
  ext T
  rw [C.mem_fullTriangles, mem_union, C.mem_basicTriangles, C.mem_baseTriangles]
  constructor
  · rintro ⟨ht, p, hp, q, hq, rfl⟩
    by_cases hb : p ∈ bases (F \ C.B)
    · obtain ⟨b, hb, hpb⟩ := mem_biUnion.mp hb
      have hl := C.released_base hb hp hpb
      obtain ⟨d, hd, _⟩ := C.input _ hl
      exact .inr ⟨ht, _, _, _, ⟨_, hl, hpb, hd⟩, hq, rfl⟩
    have hnb := mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1, hb⟩
    obtain ⟨k, hk⟩ := C.tag_of_red hq
    have heq : k = t := by
      by_contra hkt
      have hpl : C.PlainKey e k := ⟨p, hnb, q, hk, hq, ht⟩
      have hkr : k ≠ r := fun he => C.exterior_pair h A.single A.long A.left A.right
        A.ef A.eg A.fg (he ▸ hpl.any) A.first.basic.any A.second.basic.any A.first.basic.1
      exact C.no_list_triple h A.single A.long A.right A.left A.eg A.ef A.fg.symm
        hpl A.second.basic.plain (.inr J) hkr hkt (A.distinct h)
    subst k
    obtain rfl := C.exterior_tag hk A.mid.basic.1
    exact .inl ⟨ht, _, hnb, _, A.mid.basic.1, rfl⟩
  rintro (⟨ht, p, hp, q, hq, rfl⟩|⟨ht, p, d, q, hp, hq, rfl⟩)
  · exact ⟨ht, _, C.nonbase_blue hp, _, .inl hq, rfl⟩
  exact ⟨ht, _, hp.blue h.feasible, _, hq, rfl⟩

include hinj in
theorem long_limit (J : C.BaseKey f t) : (C.baseTriangles e).card ≤ 1 := by
  rw [← C.card_baseKeys h A.single A.long]
  refine card_le_one.mpr ?_
  intro k hk l hl
  by_contra hn
  rw [mem_baseKeys] at hk hl
  exact (C.base_pair_limit h hinj A.single A.left A.long A.ef.symm J hk hl hn).elim
    (A.long_key h hk).2.symm (A.long_key h hl).2.symm

theorem second_single (J : C.BaseKey f t) (ht : T ∈ C.basicTriangles g) :
    SinglePartner F S T := by
  obtain ⟨p, hp, rfl⟩ := A.second.only ht
  obtain ⟨P, hP, hn, hm⟩ := C.base_loose_single h A.single A.left A.right A.fg J hp
    (a := r) (.inl ⟨A.second.basic.1, rfl⟩) (C.mem_basicTriangles.mp ht).1 (A.distinct h)
  exact ⟨P, hP, hn, not_disjoint_iff.mpr ⟨p, by simp, hm⟩⟩

theorem first_single (K : C.BaseKey e k) (ht : T ∈ C.basicTriangles f) :
    SinglePartner F S T := by
  obtain ⟨p, hp, rfl⟩ := A.first.only ht
  obtain ⟨P, hP, hn, hm⟩ := C.base_loose_single h A.single A.long A.left A.ef K hp
    (a := r) (.inl ⟨A.first.basic.1, rfl⟩) (C.mem_basicTriangles.mp ht).1 (A.long_key h K).1.symm
  exact ⟨P, hP, hn, not_disjoint_iff.mpr ⟨p, by simp, hm⟩⟩

theorem no_long_base (ht : T ∈ C.basicTriangles f) (hn : ¬ SinglePartner F S T) :
    C.baseTriangles e = ∅ := by
  by_contra he
  obtain ⟨k, hk⟩ := base_triangles_nonempty (nonempty_iff_ne_empty.mpr he)
  exact hn (A.first_single h hk ht)

end TripleOne
end Tuza.ColorPlan
