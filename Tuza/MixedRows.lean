import Tuza.MixedChoice
import Tuza.TurnRow

/-! # Both five-group replacements for an inner mixed adjacency (§9.2) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ c : V}

set_option maxHeartbeats 1000000 in
-- Checking disjointness of all seventeen edges in each of the two replacements.
include h in
theorem PriorityJoin.mixed_rows
    (J : C.PriorityJoin (tri u v x) (tri u w y) s(u, v) s(u, w) s(v, w))
    (E : C.SideBase (tri u v x) s(u, v) s(u, x) s(x, z) d s(u, z))
    (R : C.SideBase (tri u v x) s(u, v) s(u, x) s(x, c) s(α, β) s(u, c))
    (hz : s(u, z) ∉ extended G F) (hc : s(u, c) ∉ extended G F)
    (hj : j ∈ books (F \ C.B))
    (hp : j = {tri y α z, tri y α β} ∨ j = {tri z α y, tri z α β})
    (hn : [u, v, w, x, y, z, c, α, β].Nodup) : False := by
  obtain ⟨i, hi, hfi, hdi⟩ := R.call.source (show F \ C.B ⊆ F \ C.B from Subset.rfl)
  have hi' := mem_filter.mp hi
  have heq := (h.feasible.valid _ (mem_sdiff.mp hi'.1).1).source_at hi'.2 hfi hdi
  let D := ({{tri u v x}, {tri u w y}, i, j} : GroupFamily (Sym2 V))
  have hL := C.single_ordinary J.left
  have hR := C.single_ordinary J.right
  have hD : D ⊆ F \ C.B := insert_subset hL (insert_subset hR
    (insert_subset hi'.1 (singleton_subset_iff.mpr (mem_filter.mp hj).1)))
  have hd : d ∉ occupied D := by
    have hd' := C.calls_free h.feasible E.call
    have hS : d ∉ tri u v x := fun hh => hd' (mem_biUnion.mpr ⟨_, hL, by simpa using hh⟩)
    have hT : d ∉ tri u w y := fun hh => hd' (mem_biUnion.mpr ⟨_, hR, by simpa using hh⟩)
    have hiout : d ∉ support i := fun hm => E.call.ordinary_target h J.left E.edge E.red
      E.triangle hi hm (z := x) (.inl (by simp)) (by rw [heq, on_pair]; simp)
    have hjout : d ∉ support j := fun hm => E.call.ordinary_target h J.left E.edge E.red
      E.triangle hj hm (z := z) (.inr (.inl (by simp)))
      (by rcases hp with rfl|rfl <;> rw [on_pair] <;> simp)
    simp [D, occupied, hS, hT, hiout, hjout]
  have hcost : score D + 1 < 16 := by
    have hle : D.card ≤ 4 := (card_insert_le _ _).trans (Nat.succ_le_succ card_le_three)
    have hbooks : (books D).card ≤ 2 := by
      refine (card_le_card (show books D ⊆ {i, j} from ?_)).trans (card_le_two)
      intro a ha
      obtain ⟨ha, hac⟩ := mem_filter.mp ha
      simp only [D, mem_insert, mem_singleton] at ha
      rcases ha with rfl|rfl|hh
      · simp at hac
      · simp at hac
      · simpa using hh
    unfold score
    omega
  have hfree (a : Sym2 V) : a = s(v, w) ∨ a = s(u, z) ∨ a = s(u, c) →
      a ∈ G.edgeSet ∧ a ∉ extended G F := by
    rintro (rfl|rfl|rfl)
    · exact ⟨triangle_subset_edges G J.contact (by simp), J.outer⟩
    · exact ⟨triangle_subset_edges G E.triangle (by simp), hz⟩
    · exact ⟨triangle_subset_edges G R.triangle (by simp), hc⟩
  have front := (Replacement.single u v w).join (Replacement.single u y z)
  rcases hp with hp|hp
  · have row := ((front.join (Replacement.single α z x)).join
      (Replacement.single α β y)).join (Replacement.book c x β u)
    refine E.call.turn_row h hD row ?_ hcost hd ?_
    · clear * - hn
      simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil] at hn
      simp only [List.cons_append, List.nil_append, List.nodup_cons, List.nodup_nil,
        List.mem_cons, List.not_mem_nil, Sym2.eq_iff]
      grind only
    intro a ha
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at ha
    simp only [D, occupied, biUnion_insert, singleton_biUnion, support_singleton, heq, hp,
      support_pair, mem_union, book_sides, mem_insert, mem_singleton]
    grind only [Sym2.eq_swap]
  have row := ((front.join (Replacement.single α β c)).join
    (Replacement.single c u x)).join (Replacement.book z x α β)
  refine E.call.turn_row h hD row ?_ hcost hd ?_
  · clear * - hn
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil] at hn
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.nodup_nil,
      List.mem_cons, List.not_mem_nil, Sym2.eq_iff]
    grind only
  intro a ha
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at ha
  simp only [D, occupied, biUnion_insert, singleton_biUnion, support_singleton, heq, hp,
    support_pair, mem_union, book_sides, mem_insert, mem_singleton]
  grind only [Sym2.eq_swap]

end Tuza.ColorPlan
