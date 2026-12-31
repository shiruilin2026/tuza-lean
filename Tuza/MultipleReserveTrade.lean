import Tuza.MultipleReserveZero

/-! # Removing a marked edge in the common-endpoint exchange -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H D : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {P : Finset (Finset (Sym2 V))} {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z q : V} {p : PageGroup (Sym2 V)}


variable {L : List (Sym2 V)}
include h in
theorem MergedRequests.reserve_pool (A : C.MergedRequests D P f g r) (hnp : p ∉ C.B)
    (hi : i ∈ books (F \ C.B)) (hj : j ∈ books (F \ C.B)) (hp : p ∈ books F)
    (hf : f ∈ fixedEdges i) (hg : g ∈ fixedEdges j)
    (hij : i ≠ j) (hip : i ≠ p) (hjp : j ≠ p)
    (row : Replacement L 12) (hn : L.Nodup)
    (he : ∀ x ∈ L, (x ∈ support i ∧ x ≠ f) ∨ (x ∈ support j ∧ x ≠ g) ∨ x ∈ C.zone p) :
    False := by
  have hiF := (mem_sdiff.mp (mem_filter.mp hi).1).1
  have hjF := (mem_sdiff.mp (mem_filter.mp hj).1).1
  have hpF := (mem_filter.mp hp).1
  have hfz : f ∈ C.zone i := zone_mem_of_support (fixed_subset _ hf)
  have hgz : g ∈ C.zone j := zone_mem_of_support (fixed_subset _ hg)
  obtain ⟨k,hk⟩ := C.tag_of_red A.red
  obtain ⟨H,ho,hsub,hback,hout⟩ := C.expose_tagged h hk
  let E := D ∪ {i,j,p}
  have hs : D ⊆ F := A.single.1.trans sdiff_subset
  have hEH : E ⊆ H := union_subset (A.single.1.trans hsub)
    (insert_subset (hsub (mem_filter.mp hi).1)
      (insert_subset (hsub (mem_filter.mp hj).1)
        (singleton_subset_iff.mpr (hsub (mem_sdiff.mpr ⟨hpF,hnp⟩)))))
  have hd : ∀ b ∈ books F, b ∉ D := fun _ hb =>
    (show DeletedSingles D F from ⟨hs,A.single.2⟩).not_book hb
  have hcost : score E ≤ score D + 12 := by
    have hle : E.card ≤ D.card + 3 :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_le_three _)
    have hb : (books E).card ≤ 3 := by
      refine (card_le_card (show books E ⊆ {i,j,p} from ?_)).trans card_le_three
      intro b hb
      obtain ⟨hb,hc⟩ := mem_filter.mp hb
      exact (mem_union.mp hb).resolve_left fun hm => by
        have := A.single.2 _ hm
        omega
    unfold score
    omega
  have pool {x} (hx : x ∈ L) :
      x ∈ occupied H ∧ x ∈ G.edgeSet ∧ x ∉ occupied (H \ E) ∧
        x ∉ occupied D ∧ x ≠ f ∧ x ≠ g := by
    have good {b} (hb : b ∈ F) (hb' : b ∉ C.B) (hbE : b ∈ E) (hbD : b ∉ D) (hz : x ∈ C.zone b) :
        x ∈ occupied H ∧ x ∈ G.edgeSet ∧ x ∉ occupied (H \ E) ∧ x ∉ occupied D := by
      have hxb : x ∈ support b := by simpa [zone,hb'] using hz
      have hbh := hsub (mem_sdiff.mpr ⟨hb,hb'⟩)
      refine ⟨support_subset_occupied hbh hxb,zone_edge h.feasible hb hz,?_,?_⟩
      · intro hm
        obtain ⟨q,hq,hxq⟩ := mem_biUnion.mp hm
        obtain ⟨hq,hn⟩ := mem_sdiff.mp hq
        exact hn (ho.feasible.owner hbh hq hxb hxq ▸ hbE)
      · intro hm
        obtain ⟨q,hq,hxq⟩ := mem_biUnion.mp hm
        exact hbD ((zone_owner h.feasible hb (hs hq) hz (zone_mem_of_support hxq)).symm ▸ hq)
    rcases he x hx with ⟨hx,hn⟩|⟨hx,hn⟩|hx
    · have hz : x ∈ C.zone i := zone_mem_of_support hx
      obtain ⟨h₁,h₂,h₃,h₄⟩ := good hiF (mem_sdiff.mp (mem_filter.mp hi).1).2 (by simp [E]) (A.single.not_book hi) hz
      exact ⟨h₁,h₂,h₃,h₄,hn,fun hh => hij (zone_owner h.feasible hiF hjF (hh ▸ hz) hgz)⟩
    · have hz : x ∈ C.zone j := zone_mem_of_support hx
      obtain ⟨h₁,h₂,h₃,h₄⟩ := good hjF (mem_sdiff.mp (mem_filter.mp hj).1).2 (by simp [E]) (A.single.not_book hj) hz
      exact ⟨h₁,h₂,h₃,h₄,fun hh => hij (zone_owner h.feasible hiF hjF hfz (hh ▸ hz)),hn⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := good hpF hnp (by simp [E]) (hd p hp) hx
    exact ⟨h₁,h₂,h₃,h₄,fun hh => hip (zone_owner h.feasible hiF hpF hfz (hh ▸ hx)),
      fun hh => hjp (zone_owner h.feasible hjF hpF hgz (hh ▸ hx))⟩

  obtain ⟨B,hB,hscore,hsub⟩ := row G hn fun _ hx => (pool hx).2.1
  have hdis : Disjoint (occupied (allSingles P)) (occupied B) := by
    rw [occupied_allSingles]
    apply disjoint_left.mpr
    intro x hx hm
    obtain ⟨hx',_,_,hd,hf,hg⟩ := pool (hsub _ hm)
    rcases A.bound x hx (hback hx') with hh|hh|hh|hh
    · exact hd hh
    · exact hf hh
    · exact hg hh
    · exact hout (hh ▸ hx')
  obtain ⟨hn',hsc⟩ := A.packing.feasible.paste_score (triangles_triple G) hB hdis
  have hnew : Disjoint (occupied (allSingles P ∪ B)) (occupied (H \ E)) := by
    rw [occupied_union,occupied_allSingles,disjoint_union_left]
    refine ⟨disjoint_left.mpr ?_,disjoint_left.mpr (fun _ hx => (pool (hsub _ hx)).2.2.1)⟩
    intro x hx hm
    have hn' := disjoint_right.mp (ho.feasible.disjoint_parts hEH) hm
    have hext : x ∈ extended G F := hback (in_old_support hm)
    rcases A.bound x hx hext with ha|ha|ha|ha
    · exact hn' (occupied_mono subset_union_left ha)
    · exact hn' (ha.symm ▸ support_subset_occupied (by simp [E] : i ∈ E) (fixed_subset _ hf))
    · exact hn' (ha.symm ▸ support_subset_occupied (by simp [E] : j ∈ E) (fixed_subset _ hg))
    · exact hout (ha ▸ in_old_support hm)
  have hle := (ho.exchange (triangles_triple G) hEH hn' hnew).1
  rw [hsc,hscore,score_allSingles] at hle
  have := A.gain
  omega

include h in
theorem MergedRequests.reserve_row (A : C.MergedRequests D P s(u,v) s(u,w) r)
    (hnp : p ∉ C.B) (hi : i ∈ books (F \ C.B)) (hj : j ∈ books (F \ C.B))
    (hp : p ∈ books F) (hf : s(u,v) ∈ fixedEdges i) (hg : s(u,w) ∈ fixedEdges j)
    (hdi : s(x,y) ∈ closings G i) (hej : s(z,q) ∈ closings G j)
    (hd : s(x,y) ∈ C.zone p) (he : s(z,q) ∈ C.zone p)
    (hij : i ≠ j) (hxz : s(x,z) ∈ C.zone p) (hyq : s(y,q) ∈ C.zone p) : False := by
  have hip := request_target_ne hi hdi hd
  have hjp := request_target_ne hj hej he
  obtain ⟨him,hic⟩ := mem_filter.mp hi
  obtain ⟨hjm,hjc⟩ := mem_filter.mp hj
  have hiF := (mem_sdiff.mp him).1
  have hjF := (mem_sdiff.mp hjm).1
  obtain rfl := (h.feasible.valid _ hiF).source_at hic hf hdi
  obtain rfl := (h.feasible.valid _ hjF).source_at hjc hg hej
  have hn := joint_distinct h.feasible hiF hjF hij
    (show G.Adj x y from (mem_closings.mp hdi).1).ne
    (show G.Adj z q from (mem_closings.mp hej).1).ne
  have row := (((Replacement.single v x y).join (Replacement.single w z q)).join
    (Replacement.single u x z)).join (Replacement.single u y q)
  refine A.reserve_pool h hnp hi hj hp hf hg hij hip hjp row ?_ ?_
  · simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at hn
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.nodup_nil,
      List.mem_cons,List.not_mem_nil,Sym2.eq_iff]
    grind only
  intro e hm
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil] at hm
  simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at hn
  clear * - hm hd he hxz hyq hn
  simp only [or_false] at hm
  rcases hm with (((rfl|rfl|rfl)|(rfl|rfl|rfl))|(rfl|rfl|rfl))|rfl|rfl|rfl
  all_goals simp only [support_pair,mem_union,book_sides,mem_insert,mem_singleton,ne_eq,Sym2.eq_iff]
  all_goals grind only

end Tuza.ColorPlan
