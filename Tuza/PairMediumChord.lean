import Tuza.PairBaseTrade

/-! # Using a single base when the exterior chord blocks an endpoint (§5)

The inserted triangles are abc, axy and the base witness on bx.
Choose its input off the page that avoids bc. This makes the two
requests jointly avoidable, for a cost of at most two points.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y u : V} {d r k : Sym2 V} {U i : PageGroup (Sym2 V)}
    (M : C.PairFrame E a b c x y) (h : IsOptimal (triangles G) F)
    (hinj : C.DistinctInputs)

include h in
theorem AllPair.end_or_base (A : C.AllPair a b x) (hs : {tri a b x} ∈ F)
    (hxy : s(x, y) ∈ G.edgeSet) :
    (∃ u r, C.OpenTip b x u r ∧ r ≠ s(x, y) ∧ C.Separate r s(x, y)) ∨
    (OuterEdge G F x y ∧ C.BasicKey s(b, x) s(x, y) ∧ Two (C.BaseKey s(b, x))) := by
  have offer {v : V} (hv : C.HasBasicTip b x v) (hn : v ≠ y ∨ s(x, y) ∈ extended G F) :
      ∃ u r, C.OpenTip b x u r ∧ r ≠ s(x, y) ∧ C.Separate r s(x, y) := by
    obtain ⟨r,hr⟩ := hv
    refine ⟨v,r,hr.openTip,fun he => ?_,.of_out hr.2.1⟩
    obtain ⟨_,_,heq⟩ := hr.openTip.edge
    have hm := (hr.openTip.ends heq).2
    rw [he,Sym2.mem_iff] at hm
    exact hr.2.1 (he.symm ▸ hn.resolve_left (not_not.mpr
      (hm.resolve_left (tri_distinct hr.1).2.1.symm)))
  rcases A.cases with A|A|A
  · exact .inl (A.end_off_chord h hs hxy)
  · obtain ⟨v,hv,hvy⟩ := A.long.avoid y
    exact .inl (offer hv (.inl hvy))
  obtain ⟨u,hu⟩ := A.short
  have hw := (hu u).mpr rfl
  by_cases hn : u ≠ y ∨ s(x, y) ∈ extended G F
  · exact .inl (offer hw hn)
  push Not at hn
  obtain ⟨rfl,hext⟩ := hn
  obtain ⟨r,hr⟩ := hw
  have hd := tri_distinct hr.1
  have heq := hr.openTip.forced h.feasible (k := s(x, u)) (.inl ⟨hext,rfl⟩)
    (by simp [tri]) (by rw [ne_eq,Sym2.eq_iff]; grind only)
  exact .inr ⟨⟨hxy,hext⟩,heq.symm ▸ hr.basic,A.bases⟩

namespace PairFrame
include M

theorem chord_base_score (ho : IsOptimal (triangles G) H) (hsub : F \ C.B ⊆ H)
    (R : BaseOpening G H U (tri b x u) s(b, x) d)
    (hxy : tri a x y ∈ triangles G) (hfree : s(x, y) ∉ occupied H)
    (hu : u ∉ ({a,b,c,x,y} : Finset V)) (hdw : d ≠ s(b, c)) (hdxy : d ≠ s(x, y))
    (hi : i ∈ F \ C.B) (hwi : s(b, c) ∈ support i)
    (hav : ∃ P ∈ i, s(b, c) ∉ P ∧ d ∉ P) : False := by
  have L := M.pair_deleted hsub
  have h₃ := triangles_triple G
  have hn := M.nodup
  simp at hn
  have hd₀ : Disjoint (tri a b c) (tri a x y) := by
    simp only [tri,disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton,
      Sym2.eq_iff]
    grind only
  have hd₁ : Disjoint (tri b x u) (tri a b c) :=
    outside_clear hu (on_triangle (by simp) (by simp) (by simp))
      (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
  have hd₂ : Disjoint (tri b x u) (tri a x y) :=
    outside_clear hu (on_triangle (by simp) (by simp) (by simp))
      (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
  let P : Finset (Finset (Sym2 V)) := {tri b x u,tri a b c,tri a x y}
  have hp : IsPacking (triangles G) P :=
    (((empty_packing _).insert hxy (by simp)).insert M.abc
      (by simpa using hd₀)).insert R.triangle (by simp [hd₁,hd₂])
  have ne {S T : Finset (Sym2 V)} (hs : S ∈ triangles G) (hd : Disjoint S T) : S ≠ T := by
    obtain ⟨e,he⟩ := h₃.ne hs
    exact fun hh => disjoint_left.mp hd he (hh ▸ he)
  have hpc : P.card = 3 := by
    simp [P,ne M.abc hd₀,ne R.triangle hd₁,ne R.triangle hd₂]
  have hav' : Avoidable (H \ insert U (pairGroups a b c x y)) {s(b, c),d} := by
    intro j hj
    have hjH := (mem_sdiff.mp hj).1
    by_cases hh : j = i
    · subst j
      obtain ⟨T,hT,hb,hd⟩ := hav
      exact ⟨T,hT,disjoint_insert_left.mpr ⟨hb,disjoint_singleton_left.mpr hd⟩⟩
    obtain ⟨T,hT,hdis⟩ := ho.feasible.avoid_noncore R.off j hjH
    exact ⟨T,hT,disjoint_insert_left.mpr ⟨fun hm => hh
      (ho.feasible.owner hjH (hsub hi) (subset_support hT hm) hwi),hdis⟩⟩
  have main {e} (he : e ∈ P.biUnion id) :
      e ∈ tri b x u ∨ e ∈ occupied (pairGroups a b c x y) ∨ e = s(b, c) ∨ e = s(x, y) := by
    simp only [P,biUnion_insert,singleton_biUnion,id_eq,mem_union] at he
    rw [removed_support]
    simp only [tri_edges,mem_insert,mem_singleton,mem_union] at he ⊢
    grind only
  refine ho.base_batch_spoke L.1 R.book (L.not_book R.book) R.closing R.off (.inr hav')
    hp (empty_packing _) (by simp) ?_ (by simp) ?_ (by simp) ?_ ?_
  · intro hm
    exact R.off (L.core_mem (((main hm).resolve_left R.away).resolve_right
      (not_or.mpr ⟨hdw,hdxy⟩)))
  · intro e he heo
    rcases main he with he'|he'|rfl|rfl
    · rcases R.old _ he' heo with rfl|hh
      · exact .inl (by rw [removed_support]; simp [tri])
      · exact .inr (.inl hh)
    · exact .inl he'
    · exact .inr (.inr rfl)
    · contradiction
  · rw [M.removed_cost.2,hpc,card_empty]; decide
  · exact .inr (by rw [M.removed_cost.2,hpc,card_empty]; decide)

include h hinj in
theorem chord_base (hc : C.NoCross b c x y) (q : OuterEdge G F x y)
    (hk : C.BasicKey s(b, x) s(x, y)) (hb : Two (C.BaseKey s(b, x))) : False := by
  obtain ⟨u,d,r,W,i,hi,hwi,hav⟩ := M.chord_selection h hinj hb
  have hu : u ∉ ({a,b,c,x,y} : Finset V) := by
    refine M.external_base h (.inr rfl) W ?_
    intro l hl he hm
    rw [mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact False.elim (hc _ (by simp) he l hl)
    · exact False.elim (hc _ (by simp) he l hl)
    rw [← C.tag_exterior q.2 hl]
    exact hk
  have hbx : s(b, x) ∈ tri a b x := by simp [tri]
  obtain ⟨H,U,f,ho,hsub,hback,R,_⟩ := W.open_source h M.abx hbx
  obtain ⟨_,hb,hx⟩ := M.input_left h.feasible (.inr rfl) W
  exact M.chord_base_score ho hsub R (M.chord_triangle h.feasible q.1)
    (fun hm => q.2 (hback hm)) hu (fun hh => hb (by rw [hh]; simp))
    (fun hh => hx (by rw [hh]; simp)) hi hwi hav

end PairFrame
end Tuza.ColorPlan
