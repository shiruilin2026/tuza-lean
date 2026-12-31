import Tuza.LocalRequests

/-! # Simultaneous local D′ accounts, keeping the original light purchases -/
namespace Tuza.Requests
open Finset Sym2 Tickets ColorPlan
open Credits (bit)
open scoped BigOperators
noncomputable section
variable {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
  {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {b x a y z : V}
  {e f r : Sym2 V} {side : Bool}

theorem restricted_local (h : IsOptimal (triangles G) F) (D : C.ShortMixed b x a y e f r)
    (L : Light C b x z side) (hz : z ≠ a) (N : Neighbor) (i : I) (U : Purchase I V)
    (hu : z = y → needsE N → keep U a x y) :
    ∃ B : Purchase I V, (∀ s, Cut.Reads 8 (fun c => (B true s c).card)) ∧
      bill B + (adjusted N).transfer ≤ 14 + 28 + 27 / 4 ∧
      ∀ coin s c, Duties (U coin s c ∪ B coin s c) b x a z e f r side coin c
        ((adjusted N).policy.granted coin (s i)) := by
  by_cases hy : z = y
  · subst z
    by_cases hn : N = .priorityC false
    · subst N
      have he := hu rfl (.inl rfl)
      refine ⟨revised b x a y e f side U .fullHead i,
        revised_size _ _ _ _ _ _ _ _ _ _, ?_,
        fun coin s c => (revised_hits h D L U he 72 (by decide) i coin s c).1⟩
      change bill (revised b x a y e f side U (.portion 72) i) + (-6) ≤ _
      linarith only [revised_bill h.feasible D L U 72 (by decide) i]
    unfold adjusted
    rw [ite_eq_right hn]
    rcases restricted_cases N with hc|rfl|hc|⟨k, hk, rfl, hd⟩
    · exact ⟨ordinaryBuy b x a y e f r side N i,
        fun s => (ordinary_local _ _ _ _ _ _ _ _ _ _ s).map Finset.card,
        ordinary_budget h.feasible D L hz N i hc,
        fun coin s c => (ordinary_hits N i coin s c).add _⟩
    · obtain ⟨q, hq, hq'⟩ := D.common
      refine ⟨merged b x a y e f q r side .tails i,
        fun s => (merged_local _ _ _ _ _ _ _ _ _ _ _ s).map Finset.card, ?_,
        fun coin s c => (merged_hits hq hq' (by simp : r ∈ ({e, f, r} : Finset _))
          .tails i coin s c).add _⟩
      simpa [restricted, routine] using tails_budget h.feasible D L hz (r := r) q i
    · exact (hn hc).elim
    have he := hu rfl (.inr ⟨k, hk, rfl, hd⟩)
    have hk' : k ≤ 72 := by omega
    refine ⟨revised b x a y e f side U (.portion k hk') i,
      revised_size _ _ _ _ _ _ _ _ _ _, ?_,
      fun coin s c => (revised_hits h D L U he k hk' i coin s c).1⟩
    change bill _ + 0 ≤ _
    linarith only [revised_bill h.feasible D L U k hk' i, (show (k : ℚ) ≤ 48 by exact_mod_cast hk)]
  obtain ⟨B, hb, hh⟩ := fresh_budget h.feasible D L hz hy N i
  choose Q hQ hq using fun s => (three_tests b x a z e f side).cheapest (B true s)
  let A : Purchase I V := fun coin => if coin then Q else B false
  refine ⟨A, fun s => (hQ s).map Finset.card, ?_, fun coin s c => ?_⟩
  · have he : bill A ≤ bill B := by
      refine price_mono ?_
      rintro (_|_) s c
      · exact le_rfl
      exact Nat.cast_le.mpr (hq s c).1
    refine le_trans (add_le_add he le_rfl) ?_
    simpa [adjusted, apply_ite] using hb
  apply Duties.add
  cases coin
  · simpa [adjusted, apply_ite, A] using hh false s c
  obtain ⟨t, ht, he⟩ := (hq s c).2
  obtain ⟨h₀, h₃⟩ := Prod.mk.inj ht
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h₀
  change Duties (Q s c) _ _ _ _ _ _ _ _ _ _ _
  rw [he]
  simpa [adjusted, apply_ite, Duties, h₁, h₂, h₃] using hh true s t

namespace Ticket
variable {J : Type*} [Fintype J]

/-- Simultaneous purchases in list form. The price bounds exactly the
same list of charges as the local upper count, even on overlap. -/
theorem local_accounts (h : IsOptimal (triangles G) F) (T : J → Ticket C I) (U : Purchase I V)
    (hu : ∀ j, (T j).z = (T j).y → needsE (T j).neighbor → keep U (T j).a (T j).x (T j).y) :
    ∃ W : J → Purchase I V,
      (∀ j, bill (W j) + (adjusted (T j).neighbor).transfer ≤ 14 + 28 + 27 / 4) ∧
      (∀ s, Cut.Counts 8 (Fintype.card J) (combine univ W true s)
        (fun c => ∑ j, ((W j true s c).card : ℝ))) ∧
      ∀ j coin s c, (T j).due (U coin s c ∪ combine univ W coin s c) coin s c := by
  choose W hl hw hd using fun j => restricted_local h (T j).mixed (T j).light
    (T j).fresh (T j).neighbor (T j).index U (hu j)
  refine ⟨W, hw, fun s => ?_, fun j coin s c => ?_⟩
  · exact (Cut.Counts.purchases univ (fun j => W j true s) (fun j _ => hl j s)).relax
      le_rfl (by simp)
  have hs : U coin s c ∪ W j coin s c ⊆ U coin s c ∪ combine univ W coin s c :=
    union_subset_union (Subset.refl _) (subset_biUnion_of_mem (fun i => W i coin s c) (mem_univ j))
  have hh {S} (hh : Hits (U coin s c ∪ W j coin s c) S) :
      Hits (U coin s c ∪ combine univ W coin s c) S :=
    hh.imp fun _ H => ⟨hs H.1, H.2⟩
  have ht := hd j coin s c
  exact ⟨fun h => hh (ht.1 h), fun h k => hh (ht.2.1 h k), fun h k => hh (ht.2.2 h k)⟩

end Ticket
end
end Tuza.Requests
