import Tuza.GuardDistance

/-! # Inserting the choice, the common contact and a base contact (§6.4)

Retain an avoiding page at the target. The rotated source can also
retain a page if it supplies one of the choice spokes. This leaves
a new family of at least the old score before using the extra witness.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F H A : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R : Finset (Sym2 V)} {m a b r k e f s l t q g d : Sym2 V}

/-- A base belongs to the ordinary core but to no single. -/
theorem Calls.base_regular (hc : C.Calls g d) (h : IsFeasible (triangles G) F)
    (hs : {S} ∈ F) : g ∈ core (F \ C.B) ∧ g ∉ S := by
  obtain ⟨j,hj,hg,_⟩ := hc
  obtain ⟨hj,hc⟩ := mem_filter.mp (C.ordinary hj)
  have hn : j ≠ {S} := by rintro rfl; simp at hc
  exact ⟨mem_biUnion.mpr ⟨_,hj,hg⟩,fun h' =>
    disjoint_left.mp (h.disjoint (mem_sdiff.mp hj).1 hs hn) (fixed_subset _ hg)
      (by simpa using h')⟩

namespace GuardAt
variable (J : C.GuardAt S T m R a b r k) (L : C.GuardArm T b k f g t q d)
  (D : C.Distant S T d) (h : IsFeasible (triangles G) F)
include J L h

theorem arm_pack :
    IsPacking (triangles G) {R,{a,b,r},{f,g,t}} ∧
      ({R,{a,b,r},{f,g,t}} : Finset (Finset (Sym2 V))).card = 3 := by
  obtain ⟨hgo,hgS⟩ := L.source.base_regular h J.regular.single
  have hgT := (L.source.base_regular h J.other).2
  have hrg : g ∉ R := fun hm => hgS ((J.regular.only_single hm hgo).symm ▸ J.regular.unused)
  have hrt : t ∉ R := fun ht => C.tag_out h L.tag (J.regular.occupied ht)
  have hrf := J.cross h L.demand
  have hr := C.tag_out h J.tag
  have ht := C.tag_out h L.tag
  have ha := IsFeasible.single_sub (C.single_ordinary J.regular.single) J.first
  have hb := IsFeasible.single_sub (C.single_ordinary J.other) J.second
  have hf := IsFeasible.single_sub (C.single_ordinary J.other) L.demand
  have hg := core_subset _ hgo
  have haf : a ≠ f := fun heq => disjoint_left.mp (J.sep h) J.first (heq.symm ▸ L.demand)
  have hrg' := (C.tag_separation h J.tag L.tag L.distinct).1
  have hfb := L.diff
  have ha' := J.first
  have hb' := J.second
  refine three_disjoint J.regular.triangle J.triad L.triad (J.initial h) ?_ ?_
  · exact disjoint_right.mpr fun e he => by
      simp only [mem_insert,mem_singleton] at he
      grind only
  · refine disjoint_left.mpr fun e he he' => ?_
    simp only [mem_insert,mem_singleton] at he he'
    grind only

include D in
theorem turn (ho : IsFeasible (triangles G) H) (hsub : F \ C.B ⊆ H)
    (hr : r ∉ occupied H) (ht : t ∉ occupied H)
    (hback : d ∈ occupied H → d ∈ occupied (F \ C.B)) :
    ∃ A, IsFeasible (triangles G) A ∧ score H ≤ score A ∧ bases A ⊆ insert d (bases H) ∧
      occupied A ⊆ insert d (insert r (insert t (occupied H))) ∧
      ∀ e ∈ S, e ≠ a → e ≠ m → e ∉ occupied A := by
  have h3 := triangles_triple G
  let Z : GroupFamily (Sym2 V) := {{S},{T}}
  let P := ({R,{a,b,r},{f,g,t}} : Finset (Finset (Sym2 V)))
  obtain ⟨hZ,hZ6⟩ := J.deleted hsub
  obtain ⟨hp,hp3⟩ := J.arm_pack L h
  obtain ⟨j,hj,hgj,hd⟩ := L.source
  obtain ⟨hjm,hjc⟩ := mem_filter.mp (C.ordinary hj)
  have hjH := hsub hjm
  have hjn : j ∉ Z := by
    simp only [Z,mem_insert,mem_singleton]
    rintro (rfl|rfl) <;> simp at hjc
  have hj' : j ∈ books (H \ Z) := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hjH,hjn⟩,hjc⟩
  have hav := D.avoid_choice h J.regular ho hsub (C.calls_free h L.source) hback
  have hdx : d ∉ R.erase m := fun hh => D.far
    (near_left J.regular.triangle J.regular.unused J.regular.chosen (mem_erase.mp hh).2)
  obtain ⟨B,hB,hos,hfree,hbs,hcost,_⟩ := (ho.mono sdiff_subset).turn_batch hj' hd hdx
    (J.regular.one_spoke ho hsub hjH)
    (fun i hi => hav _ (mem_sdiff.mp (mem_sdiff.mp hi).1).1)
  have hsd : S ⊆ occupied Z := IsFeasible.single_sub (by simp [Z])
  have htd : T ⊆ occupied Z := IsFeasible.single_sub (by simp [Z])
  have hP : P.biUnion id = R ∪ ({a,b,r} ∪ {f,g,t}) := by simp [P]
  have hdP : d ∉ P.biUnion id := by
    rw [hP]
    intro hm
    apply D.far
    rcases mem_union.mp hm with hm|hm
    · exact near_left J.regular.triangle J.regular.unused J.regular.chosen hm
    exact (mem_union.mp hm).elim (near_left J.triad J.first (by simp))
      (near_right L.triad L.demand (by simp))
  have hdis := ho.disjoint_parts hZ
  have hsep : Disjoint (occupied (allSingles P)) (occupied B) := by
    rw [occupied_allSingles]
    refine disjoint_left.mpr fun e he heB => ?_
    have her := (mem_insert.mp (hos heB)).resolve_left (fun heq => hdP (heq ▸ he))
    have hen := disjoint_right.mp hdis her
    have heH := occupied_mono sdiff_subset her
    have hen' := disjoint_left.mp hfree heB
    rw [hP] at he
    rcases mem_union.mp he with he|he
    · by_cases hm : e = m
      · exact hen (hsd (hm.symm ▸ J.regular.unused))
      exact hen' (mem_union_right _ (mem_erase.mpr ⟨hm,he⟩))
    have ha := hsd J.first
    have hb := htd J.second
    have hf := htd L.demand
    have heg : e ≠ g := fun heq => hen' (mem_union_left _ (heq.symm ▸ hgj))
    simp only [mem_union,mem_insert,mem_singleton] at he
    grind only
  have hA := hp.feasible.union hB hsep
  refine ⟨_,hA,?_,?_,?_,?_⟩
  · have hold := score_union (show Disjoint Z (H \ Z) from disjoint_sdiff)
    rw [union_sdiff_of_subset hZ] at hold
    change score Z = 6 at hZ6
    rw [J.regular.count] at hcost
    rw [score_union (hp.feasible.disjoint_of_occupied h3 hsep),score_allSingles,hp3]
    omega
  · intro u hu
    obtain ⟨i,hi,hui⟩ := mem_biUnion.mp hu
    obtain ⟨hi,hic⟩ := mem_filter.mp hi
    rcases mem_union.mp hi with hi|hi
    · obtain ⟨p,_,rfl⟩ := mem_image.mp hi
      simp at hic
    rcases mem_insert.mp (hbs (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hic⟩,hui⟩)) with he|he
    · exact mem_insert.mpr (.inl he)
    obtain ⟨v,hv,huv⟩ := mem_biUnion.mp he
    obtain ⟨hv,hvc⟩ := mem_filter.mp hv
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨(mem_sdiff.mp hv).1,hvc⟩,huv⟩)
  · rw [occupied_union,occupied_allSingles,hP]
    have ha := occupied_mono hZ (hsd J.first)
    have hb := occupied_mono hZ (htd J.second)
    have hf := occupied_mono hZ (htd L.demand)
    have hg := support_subset_occupied hjH (fixed_subset _ hgj)
    intro u hu
    rcases mem_union.mp hu with hu|hu
    · rcases mem_union.mp hu with hu|hu
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
          (occupied_mono hsub (J.regular.occupied hu))))
      simp only [mem_union,mem_insert,mem_singleton] at hu ⊢
      grind only
    rcases mem_insert.mp (hos hu) with hu|hu
    · exact mem_insert.mpr (.inl hu)
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (occupied_mono sdiff_subset hu)))
  · intro u hu hua hum
    rw [occupied_union,occupied_allSingles,hP]
    have huR : u ∉ R := fun he => hum (J.regular.only_single he
      (mem_biUnion.mpr ⟨_,C.single_ordinary J.regular.single,by simpa using hu⟩))
    have hun := disjoint_left.mp (J.sep h) hu
    have hb := J.second
    have hf := L.demand
    have hug : u ≠ g := fun heq => (L.source.base_regular h J.regular.single).2 (heq ▸ hu)
    have huH := occupied_mono hZ (hsd hu)
    have hud : u ≠ d := fun heq => D.far
      (near_left ((h.valid _ J.regular.single).subset (mem_singleton_self _)) hu hu (heq ▸ hu))
    have huB : u ∉ occupied B := fun hm => disjoint_left.mp hdis (hsd hu)
      ((mem_insert.mp (hos hm)).resolve_left hud)
    simp only [mem_union,mem_insert,mem_singleton]
    grind only

end GuardAt
end Tuza.ColorPlan
