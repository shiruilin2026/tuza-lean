import Tuza.MergedRequests
import Tuza.GuardRows

/-! # Spending the score of three books while releasing two bases -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H D : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {P : Finset (Finset (Sym2 V))} {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {p : PageGroup (Sym2 V)} {L : List (Sym2 V)}

theorem zone_mem_of_support (hx : e ∈ support i) : e ∈ C.zone i := by
  unfold zone
  split
  · exact mem_insert_of_mem hx
  · exact hx

theorem zone_sub_extended (hi : i ∈ F) : C.zone i ⊆ extended G F := by
  unfold zone
  split
  next hb => exact C.block_subset_extended hb
  next => exact fun _ he => mem_union_left _ (support_subset_occupied hi he)

theorem request_target_ne (hi : i ∈ books (F \ C.B)) (hd : d ∈ closings G i)
    (hp : d ∈ C.zone p) : i ≠ p := by
  rintro rfl
  rw [zone,ite_eq_right (mem_sdiff.mp (mem_filter.mp hi).1).2] at hp
  exact (mem_closings.mp hd).2.1 hp

include h in
theorem MergedRequests.pool (A : C.MergedRequests D P f g r) (hr : r ∉ extended G F)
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
  let E := D ∪ {i,j,p}
  have hs : D ⊆ F := A.single.1.trans sdiff_subset
  have hE : E ⊆ F := union_subset hs
    (insert_subset hiF (insert_subset hjF (singleton_subset_iff.mpr hpF)))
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
      x ∈ extended G F ∧ x ∈ G.edgeSet ∧ x ∉ occupied (F \ E) ∧
        x ∉ occupied D ∧ x ≠ f ∧ x ≠ g := by
    have good {b} (hb : b ∈ F) (hbE : b ∈ E) (hbD : b ∉ D) (hz : x ∈ C.zone b) :
        x ∈ extended G F ∧ x ∈ G.edgeSet ∧ x ∉ occupied (F \ E) ∧ x ∉ occupied D := by
      refine ⟨zone_sub_extended hb hz,zone_edge h.feasible hb hz,?_,?_⟩
      · intro hm
        obtain ⟨q,hq,hxq⟩ := mem_biUnion.mp hm
        obtain ⟨hq,hn⟩ := mem_sdiff.mp hq
        exact hn (zone_owner h.feasible hb hq hz (zone_mem_of_support hxq) ▸ hbE)
      · intro hm
        obtain ⟨q,hq,hxq⟩ := mem_biUnion.mp hm
        exact hbD ((zone_owner h.feasible hb (hs hq) hz (zone_mem_of_support hxq)).symm ▸ hq)
    rcases he x hx with ⟨hx,hn⟩|⟨hx,hn⟩|hx
    · have hz : x ∈ C.zone i := zone_mem_of_support hx
      obtain ⟨h₁,h₂,h₃,h₄⟩ := good hiF (by simp [E]) (A.single.not_book hi) hz
      exact ⟨h₁,h₂,h₃,h₄,hn,fun hh => hij (zone_owner h.feasible hiF hjF (hh ▸ hz) hgz)⟩
    · have hz : x ∈ C.zone j := zone_mem_of_support hx
      obtain ⟨h₁,h₂,h₃,h₄⟩ := good hjF (by simp [E]) (A.single.not_book hj) hz
      exact ⟨h₁,h₂,h₃,h₄,fun hh => hij (zone_owner h.feasible hiF hjF hfz (hh ▸ hz)),hn⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := good hpF (by simp [E]) (hd p hp) hx
    exact ⟨h₁,h₂,h₃,h₄,fun hh => hip (zone_owner h.feasible hiF hpF hfz (hh ▸ hx)),
      fun hh => hjp (zone_owner h.feasible hjF hpF hgz (hh ▸ hx))⟩

  obtain ⟨B,hB,hscore,hsub⟩ := row G hn fun _ hx => (pool hx).2.1
  have hdis : Disjoint (occupied (allSingles P)) (occupied B) := by
    rw [occupied_allSingles]
    apply disjoint_left.mpr
    intro x hx hm
    obtain ⟨hx',_,_,hd,hf,hg⟩ := pool (hsub _ hm)
    rcases A.bound x hx hx' with hh|hh|hh|hh
    · exact hd hh
    · exact hf hh
    · exact hg hh
    · exact hr (hh ▸ hx')
  obtain ⟨hn',hsc⟩ := A.packing.feasible.paste_score (triangles_triple G) hB hdis
  have hnew : Disjoint (occupied (allSingles P ∪ B)) (occupied (F \ E)) := by
    rw [occupied_union,occupied_allSingles,disjoint_union_left]
    refine ⟨disjoint_left.mpr ?_,disjoint_left.mpr (fun _ hx => (pool (hsub _ hx)).2.2.1)⟩
    intro x hx hm
    have hn' := disjoint_right.mp (h.feasible.disjoint_parts hE) hm
    have hext : x ∈ extended G F := mem_union_left _ (in_old_support hm)
    rcases A.bound x hx hext with ha|ha|ha|ha
    · exact hn' (occupied_mono subset_union_left ha)
    · exact hn' (ha.symm ▸ support_subset_occupied (by simp [E] : i ∈ E) (fixed_subset _ hf))
    · exact hn' (ha.symm ▸ support_subset_occupied (by simp [E] : j ∈ E) (fixed_subset _ hg))
    · exact hr (ha ▸ hext)
  have hle := (h.exchange (triangles_triple G) hE hn' hnew).1
  rw [hsc,hscore,score_allSingles] at hle
  have := A.gain
  omega

end Tuza.ColorPlan

