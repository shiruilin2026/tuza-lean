import Tuza.NonbaseEnd

/-! # Two omissions including reserve-strong singles (§5)

In the chordless case, a prescribed contact on ay can exclude at most
one of two reserves on ax. A block conflict requires the contact's
loose edge to go through a, so a tip conflict would use that same edge.
-/

namespace Tuza.ColorPlan.PairFrame
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y u v w : V} {r s t k : Sym2 V} (M : C.PairFrame E a b c x y)
    (h : IsOptimal (triangles G) F) (hn : C.PairClear b c x y)
    (hinj : C.DistinctInputs) (L : C.OmittedSet E)
include M h

include hn
theorem path_separate {i j : V} (hi : i = a ∨ i = b) (hj : j = a ∨ j = c) (hne : i ≠ j)
    (wu : C.OpenTip i x u r) (wv : C.OpenTip j y v s) : C.Separate r s := by
  intro g hg hr hs
  have hd := M.nodup
  simp at hd
  have eq {p q : V} := M.one_per_block (u := p) (v := q) h.feasible hn hg
  rcases wu.meets_demand hr with hu|hu <;> rcases wv.meets_demand hs with hv|hv
  · exact hne (eq (by simp; tauto) (by simp; tauto) hu hv)
  · have := eq (by simp; tauto) (by simp) hu hv
    grind only
  · have := eq (by simp) (by simp; tauto) hu hv
    grind only
  · have := eq (by simp) (by simp) hu hv
    grind only

theorem adjacent_conflict (wu : C.OpenTip a x u r) (wv : C.OpenTip a y v s)
    (hs : ¬ C.Separate r s) : s = s(a, v) := by
  unfold Separate at hs
  push Not at hs
  obtain ⟨i,hi,hri,hsi⟩ := hs
  rcases wv.side with hh|hh
  · exact hh
  have hy : OnGroup i y := zone_on hsi (by rw [hh]; simp)
  have hd := M.nodup
  simp at hd
  rcases wu.meets_demand hri with hp|hp
  · have := M.one_per_block h.feasible hn hi (by simp) (by simp) hp hy
    grind only
  · have := M.one_per_block h.feasible hn hi (by simp) (by simp) hp hy
    grind only

theorem adjacent_reserve (A : C.ReservedFirst a b x) (wv : C.OpenTip a y v s) :
    ∃ u r, C.OpenTip a x u r ∧ u ≠ v ∧ C.Separate r s := by
  obtain ⟨u,w,r,t,wu,ww,huw,hrt,_⟩ := A.options h.feasible
  have avoid {p q : V} {l m : Sym2 V} (wp : C.OpenTip a x p l) (wq : C.OpenTip a x q m)
      (hlm : C.Separate l m) (hh : ¬ C.Separate l s) : q ≠ v ∧ C.Separate m s := by
    have hms := (hlm.either_side h.feasible s).resolve_left hh
    refine ⟨fun he => ?_,hms⟩
    have heq := M.adjacent_conflict h hn wp wv hh
    obtain ⟨_,hk⟩ := wv.classed
    have hsm := wq.forced h.feasible hk (by rw [heq,← he]; exact tip_edge _ _ _) (by
      have hd := tri_distinct wq.triangle
      rw [heq,← he,ne_eq,Sym2.eq_iff]
      grind only)
    exact hh (hsm.symm ▸ hlm)
  by_cases hrs : C.Separate r s
  · by_cases hts : C.Separate t s
    · by_cases huv : u = v
      · exact ⟨w,t,ww,huv ▸ huw.symm,hts⟩
      exact ⟨u,r,wu,huv,hrs⟩
    exact ⟨u,r,wu,avoid ww wu hrt.flip hts⟩
  exact ⟨w,t,ww,avoid wu ww hrt hrs⟩

theorem no_reserve_clear (A : C.ReservePair a b x) (B : C.NonbasePair a c y) : False := by
  obtain ⟨v,w,s,t,wv,ww,hvw,he⟩ := B.basic_open_neighbors h M.acy
  obtain ⟨_,hs⟩ := wv.classed
  obtain ⟨_,ht⟩ := ww.classed
  have hst : C.Separate s t := he.elim Separate.of_out (fun hh => (Separate.of_out hh).flip)
  have hd := M.nodup
  simp at hd
  rcases A with A|A
  · obtain ⟨u,r,wu,huv,hrs⟩ := M.adjacent_reserve h hn A wv
    have hrt := M.path_separate h hn (.inl rfl) (.inr rfl) (by grind only) wu ww
    obtain ⟨_,hr⟩ := wu.classed
    obtain ⟨H,ho,hsub,hback,hru,hsv,htw⟩ := C.expose_separate_three h hr hs ht hrs hrt hst
    obtain ⟨p,wp,hpu,_⟩ := A.long.avoid u u
    exact M.no_freed_path h hn ho hsub ⟨p,u,v,w,wp.freed_of_subset hback,⟨r,wu,hru⟩,
      ⟨s,wv,hsv⟩,⟨t,ww,htw⟩,hpu,huv,hvw⟩
  obtain ⟨u,_,r,_,wu,_⟩ := A.options h.feasible
  have hrs := M.path_separate h hn (.inr rfl) (.inl rfl) (by grind only) wu wv
  have hrt := M.path_separate h hn (.inr rfl) (.inr rfl) (by grind only) wu ww
  obtain ⟨_,hr⟩ := wu.classed
  obtain ⟨H,ho,hsub,hback,hru,hsv,htw⟩ := C.expose_separate_three h hr hs ht hrs hrt hst
  obtain ⟨p,wp,hpu,hpv⟩ := A.long.avoid u v
  exact M.no_freed_path h hn ho hsub ⟨u,p,v,w,⟨r,wu,hru⟩,wp.freed_of_subset hback,
    ⟨s,wv,hsv⟩,⟨t,ww,htw⟩,hpu.symm,hpv,hvw⟩

omit hn

theorem end_blocks (hc : C.NoCross b c x y) (wu : C.OpenTip b x u r)
    (wv : C.OpenTip c y v s) (hr : C.Separate r s(x, y)) : C.Separate r s := by
  intro i hi hri hsi
  obtain ⟨p,hp,hpi⟩ : ∃ p ∈ s(b, x), OnGroup i p := by
    rcases wu.meets_demand hri with hb|hx
    · exact ⟨b,by simp,hb⟩
    · exact ⟨x,by simp,hx⟩
  obtain ⟨q,hq,hqi⟩ : ∃ q ∈ s(c, y), OnGroup i q := by
    rcases wv.meets_demand hsi with hb|hx
    · exact ⟨c,by simp,hb⟩
    · exact ⟨y,by simp,hx⟩
  have hd := M.nodup
  simp at hd
  rw [Sym2.mem_iff] at hp hq
  have he := edge_in_zone h.feasible hi hpi hqi (by grind only)
  have hedge := zone_edge h.feasible (mem_filter.mp (C.sub hi)).1 he
  have hh : C.Tag s(p, q) (C.extra i) := .inr ⟨_,hi,rfl,by rwa [zone,ite_eq_left hi] at he⟩
  have hm := M.internal_pair h.feasible (by simp; tauto) (by simp; tauto) hedge hh
  rw [mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with heq|heq|heq
  · exact hc _ (by simp [heq]) hedge _ hh
  · exact hc _ (by simp [heq]) hedge _ hh
  exact hr _ hi hri (heq ▸ he)

theorem no_nonbase_chord (hc : C.NoCross b c x y) (hxy : s(x, y) ∈ G.edgeSet)
    (hk : C.Tag s(x, y) k) (A : C.NonbasePair a b x) (B : C.NonbasePair a c y) : False := by
  obtain ⟨u,r,wu,hr,hrk⟩ := A.end_off_chord h M.abx hxy
  obtain ⟨v,s,wv,hs,hsk⟩ := B.end_off_chord h M.acy
    (show s(y, x) ∈ G.edgeSet by rw [Sym2.eq_swap]; exact hxy)
  rw [Sym2.eq_swap (a := y) (b := x)] at hs hsk
  have hrs := M.end_blocks h hc wu wv hrk
  obtain ⟨_,hru⟩ := wu.classed
  obtain ⟨_,hsv⟩ := wv.classed
  obtain ⟨H,ho,hsub,_,hu,hv,hk'⟩ := C.expose_separate_three h hru hsv hk hrs hrk hsk
  exact M.chord_open h hc ho hsub hxy hk' wu hr hu wv hs hv

include hinj L

theorem no_cross_nonbase (hcx : s(c, x) ∈ G.edgeSet) (hr : C.Tag s(c, x) k)
    (A : C.NonbasePair a b x) : False := by
  rcases A with A|A|A
  · exact M.no_cross_ordinary h hinj L hcx hr A
  · exact A.noBasic ⟨c,_,(M.cross_tips h hinj L hcx hr).1⟩
  · exact A.noBasic ⟨c,_,(M.cross_tips h hinj L hcx hr).2⟩

theorem no_nonbase_pair (A : C.NonbasePair a b x) (B : C.NonbasePair a c y) : False := by
  have hc : C.NoCross b c x y := by
    intro r hr he l ht
    rw [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact M.no_cross_nonbase h hinj L he ht A
    · exact M.swap.no_cross_nonbase h hinj L he ht B
  have hn : C.PairClear b c x y := by
    intro r hr he l ht
    rw [mem_insert,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · exact hc _ (by simp) he l ht
    · exact hc _ (by simp) he l ht
    · exact M.no_nonbase_chord h hc he ht A B
  rcases A with A|A
  · rcases B with B|B
    · exact M.no_ordinary_pair h hinj L A B
    have hn' : C.PairClear c b y x := by
      intro r hr
      rw [Sym2.eq_swap (a := y) (b := x)] at hr
      exact hn r (by simp at hr ⊢; tauto)
    exact M.swap.no_reserve_clear h hn' B (.inl A)
  exact M.no_reserve_clear h hn A B

end Tuza.ColorPlan.PairFrame
