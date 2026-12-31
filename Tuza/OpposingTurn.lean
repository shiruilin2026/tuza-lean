import Tuza.GuardTurn
import Tuza.MergedRequests

/-! # Exact charge for turning one source opposite a regular single (§13.1)

An input omitted by the block orientation is free. An occupied input
costs one, and the remaining witness must then be available.
-/
namespace Tuza
open Finset Sym2
section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F D : GroupFamily (Sym2 V)} {P Q : Finset (Finset (Sym2 V))}
  {U : PageGroup (Sym2 V)} {d w : Sym2 V} {X : Finset (Sym2 V)}

/-- Turn a book and free other requested edges, including up to one
spoke of that book. The number of groups is preserved. -/
theorem IsFeasible.turn_with_price (h : IsFeasible (triangles G) F) (hu : U ∈ books F)
    (hd : d ∈ closings G U) (hdx : d ∉ X) (hux : (X ∩ support U).card ≤ 1)
    (havoid : Avoidable (F \ {U}) (insert d X)) :
    ∃ A, IsFeasible (triangles G) A ∧ occupied A ⊆ insert d (occupied F) ∧
      Disjoint (occupied A) (fixedEdges U ∪ X) ∧ bases A ⊆ insert d (bases F) ∧
      score F ≤ score A + (if d ∈ occupied F then 1 else 0) + X.card ∧ A.card = F.card := by
  have h3 := triangles_triple G
  obtain ⟨hm,hc⟩ := mem_filter.mp hu
  obtain ⟨j,hj,hscore,hbase,hsub,hfree⟩ := (h.valid _ hm).turn hc hd
  have hs : X ∩ support j ⊆ X ∩ support U := by
    intro e he
    obtain ⟨hex,hej⟩ := mem_inter.mp he
    exact mem_inter.mpr ⟨hex,(mem_insert.mp (hsub hej)).resolve_left (fun heq => hdx (heq ▸ hex))⟩
  have hjav : Avoidable {j} X := by
    intro g hg
    obtain rfl := mem_singleton.mp hg
    by_cases hdis : Disjoint X (support g)
    · obtain ⟨u,hu⟩ := hj.nonempty
      exact ⟨u,hu,hdis.mono_right (subset_support hu)⟩
    obtain ⟨e,hex,hej⟩ := not_disjoint_iff.mp hdis
    have hnf : e ∉ fixedEdges g := by
      rw [hbase,mem_singleton]
      exact fun heq => hdx (heq ▸ hex)
    have hpage : ∃ u ∈ g, e ∉ u := by
      by_contra! hh
      exact hnf (mem_fixed_iff.mpr ⟨hej,hh⟩)
    obtain ⟨u,hu,hue⟩ := hpage
    refine ⟨_,hu,disjoint_left.mpr fun a ha hau => ?_⟩
    have hae := card_le_one.mp hux _ (hs (mem_inter.mpr ⟨ha,subset_support hu hau⟩))
      _ (hs (mem_inter.mpr ⟨hex,hej⟩))
    exact hue (hae ▸ hau)
  obtain ⟨A,ha,hao,hab,hsa,hca⟩ := hj.feasible.trim_avoiding h3 hjav
  rw [occupied_singleton] at hao hsa
  obtain ⟨B,hb,hbo,hbb,hsb,hcb⟩ :=
    (h.mono (show F \ {U} ⊆ F from sdiff_subset)).trim_avoiding h3 havoid
  have hor := h.disjoint_rest hm
  have hdis : Disjoint (occupied A) (occupied B) := by
    refine Disjoint.mono (Subset.trans (Subset.trans hao sdiff_subset) hsub) hbo ?_
    exact disjoint_insert_left.mpr ⟨fun he => (mem_sdiff.mp he).2 (mem_insert_self _ _),
      hor.mono_right sdiff_subset⟩
  have hd' := ha.disjoint_of_occupied h3 hdis
  refine ⟨_,ha.union hb hdis,?_,?_,?_,?_,?_⟩
  · rw [occupied_union]
    refine union_subset (Subset.trans (Subset.trans (Subset.trans hao sdiff_subset) hsub)
      (insert_subset_insert _ (support_subset_occupied hm))) ?_
    exact Subset.trans (Subset.trans hbo sdiff_subset)
      (Subset.trans (occupied_mono sdiff_subset) (subset_insert _ _))
  · rw [occupied_union]
    refine disjoint_union_left.mpr ⟨disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
    · intro e he
      obtain ⟨he',hn⟩ := mem_sdiff.mp (hao he)
      exact fun he => (mem_union.mp he).elim (disjoint_left.mp hfree he') hn
    · intro e he
      obtain ⟨he',hn⟩ := mem_sdiff.mp (hbo he)
      exact fun he => (mem_union.mp he).elim
        (fun hf => disjoint_right.mp hor he' (fixed_subset _ hf)) (fun hx => hn (mem_insert_of_mem hx))
  · intro e he
    obtain ⟨g,hg,heg⟩ := mem_biUnion.mp he
    obtain ⟨hg,hgc⟩ := mem_filter.mp hg
    rcases mem_union.mp hg with hg|hg
    · obtain ⟨k,hk,hek⟩ := mem_biUnion.mp (hab (mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hg,hgc⟩,heg⟩))
      obtain rfl := mem_singleton.mp (mem_filter.mp hk).1
      exact mem_insert.mpr (.inl (mem_singleton.mp (hbase ▸ hek)))
    · obtain ⟨k,hk,hek⟩ := mem_biUnion.mp (hbb (mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hg,hgc⟩,heg⟩))
      obtain ⟨hk,hkc⟩ := mem_filter.mp hk
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨(mem_sdiff.mp hk).1,hkc⟩,hek⟩)
  · have hxs := hor.mono (Subset.trans hs inter_subset_right)
      (show insert d X ∩ occupied (F \ {U}) ⊆ occupied (F \ {U}) from inter_subset_right)
    have hbill := card_le_card (union_subset
      (show X ∩ support j ⊆ insert d X from Subset.trans inter_subset_left (subset_insert _ _))
      (show insert d X ∩ occupied (F \ {U}) ⊆ insert d X from inter_subset_left))
    rw [card_union_of_disjoint hxs,card_insert_of_notMem hdx] at hbill
    have he := score_union (show Disjoint ({U} : GroupFamily _) (F \ {U}) from disjoint_sdiff)
    rw [union_sdiff_of_subset (singleton_subset_iff.mpr hm)] at he
    rw [score_union hd']
    split
    · omega
    rename_i hf
    have hbill' := card_le_card (union_subset
      (show X ∩ support j ⊆ X from inter_subset_left)
      (show insert d X ∩ occupied (F \ {U}) ⊆ X from fun x hx =>
        (mem_insert.mp (mem_inter.mp hx).1).resolve_left fun hh =>
          hf (hh ▸ occupied_mono sdiff_subset (mem_inter.mp hx).2)))
    rw [card_union_of_disjoint hxs] at hbill'
    omega
  · rw [card_union_of_disjoint hd',hca,hcb,add_comm]
    simpa using card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hm)
end

namespace ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F H A : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R : Finset (Sym2 V)} {m a b r k e f s l t q g d : Sym2 V}

namespace GuardAt
variable (J : C.GuardAt S T m R a b r k) (L : C.GuardArm T b k f g t q d)
  (h : IsFeasible (triangles G) F)
include J L h

theorem turn_priced (ho : IsFeasible (triangles G) H) (hsub : F \ C.B ⊆ H)
    (hr : r ∉ occupied H) (ht : t ∉ occupied H)
    (hav : Avoidable H (insert d (R.erase m))) (hdR : d ∉ R) (hdr : d ≠ r) (hdt : d ≠ t) :
    ∃ A, IsFeasible (triangles G) A ∧ score H + 1 ≤ score A + (if d ∈ occupied H then 1 else 0) ∧ bases A ⊆ insert d (bases H) ∧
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
  have hdx : d ∉ R.erase m := fun hh => hdR (mem_erase.mp hh).2
  have hdn := C.calls_free h L.source
  have hdS (z) (hz : z ∈ S) : z ≠ d := fun hh =>
    hdn (mem_biUnion.mpr ⟨_,C.single_ordinary J.regular.single,by rw [fixed_single,← hh]; exact hz⟩)
  have hdT (z) (hz : z ∈ T) : z ≠ d := fun hh =>
    hdn (mem_biUnion.mpr ⟨_,C.single_ordinary J.other,by rw [fixed_single,← hh]; exact hz⟩)
  obtain ⟨B,hB,hos,hfree,hbs,hcost,_⟩ := (ho.mono sdiff_subset).turn_with_price hj' hd hdx
    (J.regular.one_spoke ho hsub hjH)
    (fun i hi => hav _ (mem_sdiff.mp (mem_sdiff.mp hi).1).1)
  have hsd : S ⊆ occupied Z := IsFeasible.single_sub (by simp [Z])
  have htd : T ⊆ occupied Z := IsFeasible.single_sub (by simp [Z])
  have hP : P.biUnion id = R ∪ ({a,b,r} ∪ {f,g,t}) := by simp [P]
  have hdP : d ∉ P.biUnion id := by
    rw [hP]
    intro hm
    have ha := hdS _ J.first
    have hb := hdT _ J.second
    have hf := hdT _ L.demand
    have hg := ne_of_mem_of_not_mem L.source.base_core hdn
    simp only [mem_union,mem_insert,mem_singleton] at hm
    grind only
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
    by_cases hm : d ∈ occupied H
    · rw [ite_eq_left hm]
      split at hcost <;> omega
    rw [ite_eq_right hm]
    rw [ite_eq_right (fun hd => hm (in_old_support hd))] at hcost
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
    have hud := hdS _ hu
    have huB : u ∉ occupied B := fun hm => disjoint_left.mp hdis (hsd hu)
      ((mem_insert.mp (hos hm)).resolve_left hud)
    simp only [mem_union,mem_insert,mem_singleton]
    grind only

end GuardAt
end ColorPlan
end Tuza
