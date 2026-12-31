import Tuza.UnsharedPrice

/-! # List criteria for §15 and the two-addition case -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y R : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q d₁ d₂ f₁ f₂ : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ c δ : V}

theorem CommonContact.priority_join (W : C.CommonContact S T f g t)
    (ht : t ∉ extended G F) : C.PriorityJoin S T f g t :=
  ⟨W.first, W.second, W.left, W.right, ht, W.triad⟩

/-- The off-long contact can be selected directly from a nonempty
list of exterior additions. -/
theorem exterior_side (hs : {S} ∈ F) (hp : p ∈ S) (hn : p ≠ f)
    (hc : (C.exteriorBases p).Nonempty) :
    ∃ q d l, C.SideBase S f p q d l ∧ l ∉ extended G F := by
  have h₁ := card_pos.mpr hc
  rw [← card_exteriorOptions hs hp] at h₁
  obtain ⟨l, hl⟩ := card_pos.mp h₁
  obtain ⟨q, d, U⟩ := (mem_exteriorOptions.mp hl).side hp hn
  exact ⟨q, d, l, U, (mem_exteriorOptions.mp hl).1⟩

theorem original_unchanged (A : C.OriginalShort S f e)
    (h : ∀ p ∈ S, p ≠ f → C.fullTriangles p ⊆ C.basicTriangles p ∪ C.baseTriangles p)
    (hp : p ∈ S) (hne : p ≠ f) : C.fullTriangles p = C.basicTriangles p := by
  have h₁ := h p hp hne
  rw [A.2 p hp hne, union_empty] at h₁
  refine Subset.antisymm h₁ ?_
  intro X hX
  obtain ⟨hX, a, ha, r, hr, rfl⟩ := C.mem_basicTriangles.mp hX
  exact C.mem_fullTriangles.mpr ⟨hX, _, C.nonbase_blue ha, _, .inl hr, rfl⟩

namespace ShortSpoke
variable (B : C.ShortSpoke T g k b s j) (hf : T = {g, k, n})
    (he : C.basicTriangles n = ∅)
include B h hf he

theorem added_giant (hp : p ∈ T) (hn : p ≠ g) (hb : (C.baseTriangles p).Nonempty) :
    C.Giant T g k n b s j := by
  have hnk : n ≠ k := by
    rintro rfl
    have hm := C.mem_basicTriangles.mpr ⟨B.triangle, _, B.ordinary.nonbase, _, B.outer, rfl⟩
    rw [he] at hm
    exact notMem_empty _ hm
  have hns (l) (hl : C.BaseKey n l) : l = s := by
    obtain ⟨a, d, t, ha, htl, ht, hu⟩ := hl
    exact C.base_spoke_class h B.single (by simp [hf] : n ∈ T) B.second hnk hu
      B.triangle rfl rfl ha ht htl B.tag (mem_sdiff.mp B.ordinary.nonbase).1 B.off
  refine ⟨B.single, hf, B.book, B.spoke, B.off, B.outer, B.triangle, B.unique, ?_, ?_, hns⟩
  · rintro l ⟨hl, a, ha, ht⟩
    have hm := C.mem_basicTriangles.mpr ⟨ht, a, ha, l, hl, rfl⟩
    rw [he] at hm
    exact notMem_empty _ hm
  obtain ⟨_, hx⟩ := hb
  obtain ⟨ht, a, d, t, ha, hr, rfl⟩ := C.mem_baseTriangles.mp hx
  obtain ⟨l, hl⟩ := C.tag_of_red hr
  have hk : C.BaseKey p l := ⟨_, _, _, ha, hl, hr, ht⟩
  rw [hf, mem_insert, mem_insert, mem_singleton] at hp
  rcases hp.resolve_left hn with rfl|rfl
  · exact .inl ⟨l, hk⟩
  exact .inr (hns l hk ▸ hk)

/-- In the original and marked K cases, non-obligation suffices.
With an exterior addition, issuance is allowed. -/
theorem endpoint_of_lists (W : C.PriorityJoin S T f g t)
    (H : ¬ C.Obligation g s {f, g, t} ∨
      ∃ p ∈ T, p ≠ g ∧ (C.exteriorBases p).Nonempty) :
    C.LongEndpoint T g k b s t j := by
  rcases H with H|⟨p, hp, hn, hb⟩
  · have hst := W.not_obligated h H
    by_cases hh : ∃ p ∈ T, p ≠ g ∧ (C.baseTriangles p).Nonempty
    · obtain ⟨_, hp, hn, hb⟩ := hh
      exact of_giant_endpoint (B.added_giant h hf he hp hn hb) (fun h => (hst h).elim)
    refine .inl ⟨⟨?_, ?_⟩, hst⟩
    · intro p hp hpg hpk
      rw [hf, mem_insert, mem_insert, mem_singleton] at hp
      rw [(hp.resolve_left hpg).resolve_left hpk]
      exact he
    · exact fun p hp hpg => not_nonempty_iff_eq_empty.mp fun hb => hh ⟨p, hp, hpg, hb⟩
  obtain ⟨_, _, l, U, hl⟩ := exterior_side B.single hp hn hb
  refine of_giant_endpoint (B.added_giant h hf he hp hn ⟨_, U.member⟩) ?_
  intro _ hmark
  obtain ⟨i, hi, hm⟩ := C.inBlock l (hmark U)
  exact hl (zone_sub_extended (mem_filter.mp (C.sub hi)).1
    (show l ∈ C.zone i from by rw [zone, ite_eq_left hi]; exact hm))

end ShortSpoke

namespace Giant
variable (A : C.Giant S f e m a r i)
include h A

/-- This applies even when the long base is initially presented
as a contact with a mark. -/
theorem long_base_red (hc : C.Calls q d) (hr : C.Red l) (ht : {f, q, l} ∈ triangles G) : l = r := by
  obtain ⟨k, hk⟩ := C.tag_of_red hr
  have he := C.base_spoke_class h A.single A.first A.second (A.distinct h.feasible).1
    ht A.triangle rfl rfl hc hr hk A.tag (mem_sdiff.mp A.ordinary.nonbase).1 A.off
  exact C.exterior_tag (he ▸ hk) A.outer

include hinj in
/-- Two distinct additions on the short demand exclude every long
base contact, regardless of whether either addition has a mark. -/
theorem two_short_no_long (he : 2 ≤ (C.baseTriangles e).card) :
    C.baseTriangles f = ∅ := by
  obtain ⟨k, l, hk, hl, hkl⟩ := C.two_base h A.single A.second he
  refine eq_empty_of_forall_notMem fun X hX => ?_
  obtain ⟨ht, q, d, t, hq, hr, rfl⟩ := C.mem_baseTriangles.mp hX
  obtain rfl := A.long_base_red h hq hr ht
  have hb : C.BaseKey f t := ⟨_, _, _, hq, A.tag, hr, ht⟩
  rcases C.base_pair_limit h hinj A.single A.first A.second (A.distinct h.feasible).1
      hb hk hl hkl with rfl|rfl
  · exact C.basic_not_base h A.single A.second A.basic hk
  exact C.basic_not_base h A.single A.second A.basic hl

end Giant
end Tuza.ColorPlan
