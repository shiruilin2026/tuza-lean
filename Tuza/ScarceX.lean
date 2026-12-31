import Tuza.ScarceFrame

/-! # The two classes of type X

Only basic contacts outside the two classes are dispensable. Each
exterior class occurs on at most two demands, including the distinguished
one. This also gives the improved lengths when one class is marked.
-/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


def sharedKeys (C : ColorPlan G F) (f k l : Sym2 V) := C.basicKeys f ∩ {k,l}

theorem BaseKey.as_side (B : C.BaseKey g k) (hg : g ∈ S) (hn : g ≠ f) :
    ∃ a d r, C.SideBase S f g a d r ∧ C.Tag r k := by
  obtain ⟨a,d,r,hc,ht,hr,hT⟩ := B
  exact ⟨a,d,r,⟨hg,hn,hT,hc,hr⟩,ht⟩

namespace SplitBases
variable (A : C.SplitBases S f g m k l)
include A h

theorem common (ha : a ∈ occupied (F \ C.B) \ bases (F \ C.B))
    (ht : {f,a,p} ∈ triangles G) (hr : p ∉ extended G F) :
    ∃ T, C.CommonContact S T f a p := by
  obtain ⟨T,hT,hn,hg⟩ := A.single_partner h ha ht hr
  exact ⟨T,A.single,hT,hn.symm,A.first,hg,.inl hr,ht⟩

theorem dispense (ha : a ∈ occupied (F \ C.B) \ bases (F \ C.B))
    (ht : {f,a,p} ∈ triangles G) (hr : p ∉ extended G F) (hk : p ≠ k) (hl : p ≠ l) :
    C.Dispensable S {f,a,p} := by
  obtain ⟨T,W⟩ := A.common h ha ht hr
  obtain ⟨_,_,_,L,hL⟩ := A.left.as_side A.second A.fg.symm
  obtain ⟨_,_,_,R,hR⟩ := A.right.as_side A.last A.fm.symm
  exact A.toScarce.certify h (W.at_first h.feasible (.inl ⟨hr,rfl⟩))
    (L.at_single h.feasible A.single hL) (R.at_single h.feasible A.single hR) hk hl A.diff
    ⟨_,W.second,W.ne.symm,not_disjoint_iff.mpr ⟨a,by simp,W.right⟩⟩

include hi

theorem necessary (I : C.Incidence S T f p) (hd : C.Dispensable S T) : p ≠ k ∧ p ≠ l := by
  obtain ⟨j,n,H,hj,hn⟩ := A.toScarce.certificate h hi I hd
  have h₁ := A.classes h hi H.left
  have h₂ := A.swap.classes h hi H.right
  have h₃ := H.diff
  grind only

theorem dispense_iff (ha : a ∈ occupied (F \ C.B) \ bases (F \ C.B))
    (ht : {f,a,p} ∈ triangles G) (hr : p ∉ extended G F) :
    C.Dispensable S {f,a,p} ↔ p ≠ k ∧ p ≠ l := by
  obtain ⟨_,W⟩ := A.common h ha ht hr
  exact ⟨A.necessary h hi (W.at_first h.feasible (.inl ⟨hr,rfl⟩)),
    fun hp => A.dispense h ha ht hr hp.1 hp.2⟩

omit A in
theorem opposite_required (W : C.CommonContact S T f a p)
    (hd : C.Dispensable S {f,a,p}) : ¬ C.Dispensable T {f,a,p} :=
  fun he => W.ne (assign h hi W.first W.second hd he)

theorem base_subset : C.baseKeys g ⊆ {k,l} := by
  intro p hp
  simpa using A.classes h hi (C.mem_baseKeys.mp hp)

theorem option_subset : C.exteriorOptions g ⊆ {k,l} := by
  intro p hp
  simpa using A.classes h hi (mem_exteriorOptions.mp hp).2

theorem base_small : (C.baseTriangles g).card ≤ 2 := by
  rw [← C.card_baseKeys h A.single A.second]
  exact (card_le_card (A.base_subset h hi)).trans card_le_two

theorem option_small : (C.exteriorOptions g).card ≤ 2 :=
  (card_le_card (A.option_subset h hi)).trans card_le_two

omit hi in
theorem combined (M : Finset (Sym2 V)) (hM : C.sharedKeys f k l ⊆ M)
    (h₁ : C.exteriorOptions g ⊆ M) (h₂ : C.exteriorOptions m ⊆ M) :
    (C.exteriorOptions g).card + (C.exteriorOptions m).card + (C.sharedKeys f k l).card ≤
      2 * M.card := by
  have hd : Disjoint (C.exteriorOptions g ∩ C.exteriorOptions m) (C.sharedKeys f k l) := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    have hu := mem_exteriorOptions.mp (mem_inter.mp hp).1
    have hv := mem_exteriorOptions.mp (mem_inter.mp hp).2
    exact C.exterior_pair h A.single A.first A.second A.last A.fg A.fm A.gm
      (C.mem_basicKeys.mp (mem_inter.mp hq).1).any (.inr hu.2) (.inr hv.2) hu.1
  have hc := card_le_card (union_subset h₁ h₂)
  have hs := card_le_card (union_subset (show C.exteriorOptions g ∩ C.exteriorOptions m ⊆ M from inter_subset_left.trans h₁) hM)
  rw [card_union_of_disjoint hd] at hs
  have hh := card_union_add_card_inter (C.exteriorOptions g) (C.exteriorOptions m)
  omega

theorem four :
    (C.exteriorOptions g).card + (C.exteriorOptions m).card + (C.sharedKeys f k l).card ≤ 4 :=
  (A.combined h {k,l} inter_subset_right (A.option_subset h hi)
    (by simpa only [pair_comm l k] using A.swap.option_subset h hi)).trans
    (by have := (card_le_two : ({k,l} : Finset _).card ≤ 2); omega)

theorem one_outer (hl : l ∈ extended G F) :
    (C.exteriorOptions g).card + (C.exteriorOptions m).card + (C.sharedKeys f k l).card ≤ 2 := by
  have aux {p} (hn : p ∉ extended G F) (hp : p ∈ ({k,l} : Finset _)) : p ∈ ({k} : Finset _) :=
    mem_singleton.mpr ((mem_insert.mp hp).resolve_right (by simpa using
      (ne_of_mem_of_not_mem hl hn).symm))
  refine (A.combined h {k} (fun p hp => aux
    (C.mem_basicKeys.mp (mem_inter.mp hp).1).1 (mem_inter.mp hp).2)
    (fun p hp => aux (mem_exteriorOptions.mp hp).1 (A.option_subset h hi hp))
    (fun p hp => aux (mem_exteriorOptions.mp hp).1 ?_)).trans (by simp)
  rw [pair_comm]
  exact A.swap.option_subset h hi hp

omit hi in
theorem no_outside (hn : ∀ T ∈ C.basicTriangles f, ¬ C.Dispensable S T) :
    C.sharedKeys f k l = C.basicKeys f := by
  refine inter_eq_left.mpr ?_
  intro p hp
  obtain ⟨hr,a,ha,ht⟩ := C.mem_basicKeys.mp hp
  by_contra hh
  simp only [mem_insert,mem_singleton,not_or] at hh
  exact hn _ (C.mem_basicTriangles.mpr ⟨ht,_,ha,_,hr,rfl⟩) (A.dispense h ha ht hr hh.1 hh.2)

end SplitBases

end
end Tuza.ColorPlan

