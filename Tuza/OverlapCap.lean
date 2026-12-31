import Tuza.ObligationBook

/-! # Total enabling probability at a demand opposite a short spoke (Lemma 13.4) -/
namespace Tuza.ColorPlan
open Finset Sym2
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T U R : Finset (Sym2 V)} {f g w r a b k m t : Sym2 V} {P : PageGroup (Sym2 V)}

namespace RegularIndex
variable (X : C.RegularIndex)

/-- Regular neighbors reached through non-obligatory basic contacts. -/
def nonObligationNeighbors (S : Finset (Sym2 V)) (f r : Sym2 V) : Finset X.sites := by
  classical
  exact univ.filter fun i => ∃ b k, C.CommonContact S (X.single i) f b k ∧
    k ∉ extended G F ∧ ({f,b,k} : Finset _) ∉ C.longObligations f r

theorem nonObligation_hit (h : IsOptimal (triangles G) F)
    (A : C.ShortSpoke S f g w r P) (q : X.rows)
    (hq : X.owner q ∈ X.nonObligationNeighbors S f r) :
    ∃ b k, C.CommonContact S (X.single (X.owner q)) f b k ∧ k ∉ extended G F ∧ k ≠ r ∧
    ∃ c ∈ (X.choice q).erase (X.edge (X.owner q)), c ∈ C.conflictSet w := by
  classical
  obtain ⟨b,k,W,hk,hn⟩ := (mem_filter.mp hq).2
  have hkr : k ≠ r := by
    rintro rfl
    exact hn (mem_union_left _ (mem_obligations.mpr (.inr ⟨C.mem_basicTriangles.mpr
      ⟨W.triad,b,C.single_nonbase h.feasible W.second W.right,k,hk,rfl⟩,by simp⟩)))
  exact ⟨_,_,W,hk,hkr,W.short_conflict h hk (X.regular q)
    A.second A.diff.symm A.ordinary A.outer A.triangle hkr⟩

end RegularIndex

namespace ShortSpoke
variable (A : C.ShortSpoke S f g w r P) (h : IsOptimal (triangles G) F)
    (X : C.RegularIndex) (B : X.Plans)
include A h

/-- At most three spokes are needed, each with capacity two. -/
theorem six_cap :
    (∑ i ∈ X.nonObligationNeighbors S f r, B.p i) ≤ 6 := by
  have hc : ((C.conflictSet w).card : ℝ) ≤ 3 := by
    exact_mod_cast A.ordinary.conflict_card h.feasible
  refine (B.neighbor_bound _ (C.conflictSet w) ?_).trans (by linarith)
  intro q hq
  obtain ⟨_,_,_,_,_,c,hc,hh⟩ := X.nonObligation_hit h A q hq
  rw [X.pair,mem_insert,mem_singleton] at hc
  rcases hc with rfl|rfl
  · exact .inl hh
  exact .inr hh

/-- Any obligation reduces the pool to two spokes. -/
theorem four_cap (hu : (C.longObligations f r).Nonempty) :
    (∑ i ∈ X.nonObligationNeighbors S f r, B.p i) ≤ 4 := by
  obtain ⟨U,hu⟩ := hu
  rcases A.long_form h hu with ⟨a,rfl,ht⟩|⟨a,t,rfl,ht,ha,hout,hne⟩
  · have hc : ((C.conflictSet w).erase w).card ≤ 2 := by
      have hm : w ∈ C.conflictSet w := mem_conflictSet.mpr (.inl rfl)
      rw [card_erase_of_mem hm]
      have hx := A.ordinary.conflict_card h.feasible
      omega
    refine (B.neighbor_bound _ ((C.conflictSet w).erase w) ?_).trans ?_
    · intro q hq
      obtain ⟨_,_,W,hk,hne,c,hc,hh⟩ := X.nonObligation_hit h A q hq
      have hcm : c ∈ (C.conflictSet w).erase w := mem_erase.mpr
        ⟨fun he => A.same_red_exclusion h ht W hk hne (X.regular q) (he ▸ (mem_erase.mp hc).2),hh⟩
      rw [X.pair,mem_insert,mem_singleton] at hc
      rcases hc with rfl|rfl
      · exact .inl hcm
      exact .inr hcm
    have hc' : (((C.conflictSet w).erase w).card : ℝ) ≤ 2 := by exact_mod_cast hc
    linarith
  refine (B.neighbor_bound _ {w,a} ?_).trans ?_
  · intro q hq
    obtain ⟨_,_,W,_,_,c,hc,hh⟩ := X.nonObligation_hit h A q hq
    have hcm : c ∈ ({w,a} : Finset _) := by
      rw [mem_insert,mem_singleton]
      exact A.other_capacity h ht ha hout hne W (X.regular q) hc hh
    rw [X.pair,mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl
    · exact .inl hcm
    exact .inr hcm
  have hc : (({w,a} : Finset _).card : ℝ) ≤ 2 := by
    exact_mod_cast (show ({w,a} : Finset _).card ≤ 2 from card_le_two)
  linarith

end ShortSpoke
end
end Tuza.ColorPlan
