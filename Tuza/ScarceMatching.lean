import Tuza.ScarceGrid

/-! # A matching neighbor reduces both choices to a single spoke -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


theorem Calls.clash_count (A : C.Calls a d) (B : C.Calls b e)
    (hf : IsFeasible (triangles G) F) (hn : C.Clashes d e) : (C.oppArea d).card ≤ 1 := by
  rcases (C.oppArea d).eq_empty_or_nonempty with H|⟨x,hx⟩
  · simp [H]
  have hd := A.opp_spoke hf hx
  have ho := hn.flip.spoke hf hd
  obtain ⟨i,hi,hei,hdi,hh⟩ := id ho
  have he : C.OrdinarySpoke e := ⟨_,hi,hei,C.calls_free hf B⟩
  have hde : e ≠ d := by
    rintro rfl
    obtain ⟨t,ht,ht'⟩ := (hf.mono sdiff_subset).avoid_noncore hd.off_ordinary_core _ (mem_filter.mp hi).1
    exact disjoint_singleton_left.mp ht' (or_self_iff.mp (hh t ht))
  have he' := B.in_supplement hf he
  have h₁ : d ∈ C.conflictSet d := mem_conflictSet.mpr (.inl rfl)
  have h₂ : e ∈ C.conflictSet d := mem_conflictSet.mpr (.inr ⟨he.off_ordinary_core,ho.flip.ordinary⟩)
  have hs : C.oppArea d ⊆ ((C.conflictSet d).erase d).erase e := by
    intro x hx
    obtain ⟨hh,hx⟩ := mem_sdiff.mp (C.oppArea_sub d hx)
    exact mem_erase.mpr ⟨(ne_of_mem_of_not_mem he' hx).symm,
      mem_erase.mpr ⟨(ne_of_mem_of_not_mem (A.in_supplement hf hd) hx).symm,hh⟩⟩
  have ht := card_le_card hs
  rw [card_erase_of_mem (mem_erase.mpr ⟨hde,h₂⟩),card_erase_of_mem h₁] at ht
  have := hd.conflict_card hf
  omega

namespace PriorityJoin
variable (J : C.PriorityJoin S T f p r) (A : C.OptionSide S f g) (B : C.OptionSide T p m)
    (hr : ¬ C.ExteriorOption g r)
include J h hi A B hr

theorem cross_witness (H : C.SideBase S f g a d k) (hk : k ∉ extended G F) :
    ∃ b e, C.Calls b e ∧ C.Clashes d e := by
  obtain ⟨l,hl,hn⟩ := B.two.avoid k
  obtain ⟨b,e,U⟩ := hl.side B.edge B.other
  obtain ⟨x,y,z,w,t,rfl,rfl,rfl,rfl,rfl,hN⟩ := J.shape h.feasible
  obtain ⟨rfl,rfl⟩ := (options_either h hi J A B hN).resolve_left (fun h => hr h.2.2.1)
  exact ⟨b,e,U.call,cross_inputs h hi J A B hN H U hk hl.1 hn.symm⟩

theorem single_neighbor (I : C.RegularIndex) (P : I.Plans) :
    (I.unshared P S f g).card ≤ 1 := by
  obtain ⟨k,l,hk,hl,hn⟩ := A.two
  obtain ⟨a,d,U⟩ := hk.side A.edge A.other
  obtain ⟨b,e,H⟩ := hl.side A.edge A.other
  obtain ⟨_,_,hk',hd⟩ := J.cross_witness h hi A B hr U hk.1
  obtain ⟨_,_,hl',he⟩ := J.cross_witness h hi A B hr H hl.1
  have hu := Nat.mul_le_mul (U.call.clash_count hk' h.feasible hd)
    (H.call.clash_count hl' h.feasible he)
  refine le_trans (I.pair_count h ?_) hu
  intro n hn'
  obtain ⟨x,hx,y,hy,q,hq,ht,_⟩ := I.B_pairs h hi P U H hk.1 hl.1 hn n hn'
  exact ⟨x,hx,y,hy,q,hq,ht⟩

theorem B_matching (J' : C.PriorityJoin S U f q s) (B' : C.OptionSide U q t)
    (hs : ¬ C.ExteriorOption g s) : T = U ∧ p = q := by
  obtain ⟨x,y,z,w,v,rfl,rfl,rfl,rfl,rfl,hN⟩ := J.shape h.feasible
  obtain ⟨rfl,rfl⟩ := (options_either h hi J A B hN).resolve_left (fun h => hr h.2.2.1)
  obtain ⟨u,y',z',w',v',hT,rfl,hf,rfl,rfl,hN'⟩ := J'.shape h.feasible
  have H := options_either h hi (hT ▸ hf ▸ J' :
    C.PriorityJoin (tri u y' w') (tri u z' v') s(u,y') s(u,z') s(y',z'))
    (hT ▸ hf ▸ A : C.OptionSide (tri u y' w') s(u,y') s(x,w)) B' hN'
  obtain ⟨hg,rfl⟩ := H.resolve_left (fun h => hs h.2.2.1)
  have he : x = u ∧ y = y' ∧ w = w' := by
    rw [Sym2.eq_iff] at hf hg
    simp at hN
    grind only
  obtain ⟨rfl,rfl,rfl⟩ := he
  obtain ⟨rfl,rfl⟩ := option_matching h hi J A B hN J' B' hN'
  exact ⟨rfl,rfl⟩

end PriorityJoin

def matchB (C : ColorPlan G F) (S : Finset (Sym2 V)) (f g : Sym2 V) :=
  univ.filter fun p => ∃ T r m, C.PriorityJoin S T f p r ∧ C.OptionSide T p m ∧
    ¬C.ExteriorOption g r

def matchL (C : ColorPlan G F) (S : Finset (Sym2 V)) (f : Sym2 V) :=
  univ.filter fun p => ∃ T r m l, C.PriorityJoin S T f p r ∧ C.PriorityL T p m l

include h hi

theorem OptionSide.match_bound (A : C.OptionSide S f g) : (C.matchB S f g).card ≤ 1 := by
  refine card_le_one.mpr fun _ hp _ hq => ?_
  obtain ⟨_,_,_,J,B,hr⟩ := (mem_filter.mp hp).2
  obtain ⟨_,_,_,J',B',hs⟩ := (mem_filter.mp hq).2
  exact (J.B_matching h hi A B hr J' B' hs).2

theorem OptionSide.combined_bound (A : C.OptionSide S f g) (I : C.RegularIndex) (P : I.Plans) :
    (I.unshared P S f g).card + (C.matchB S f g).card ≤ 2 := by
  rcases (C.matchB S f g).eq_empty_or_nonempty with he|⟨p,hp⟩
  · rw [he,card_empty,add_zero]
    exact I.B_neighbors h hi P A
  obtain ⟨_,_,_,J,B,hr⟩ := (mem_filter.mp hp).2
  exact Nat.add_le_add (J.single_neighbor h hi A B hr I P) (A.match_bound h hi)

theorem PriorityL.match_bound (L : C.PriorityL S f g k) : (C.matchL S f).card ≤ 1 := by
  refine card_le_one.mpr fun _ hp _ hq => ?_
  obtain ⟨_,_,_,_,J,B⟩ := (mem_filter.mp hp).2
  obtain ⟨_,_,_,_,J',B'⟩ := (mem_filter.mp hq).2
  exact (J.L_matching h hi L B B' J').2

omit hi in
theorem matchL_tests (C : ColorPlan G F) (S : Finset (Sym2 V)) (f : Sym2 V) :
    C.Tests f (C.matchL S f) := by
  intro p hp
  obtain ⟨_,_,_,_,J,B⟩ := (mem_filter.mp hp).2
  exact ⟨C.single_edge_blue h.feasible J.right J.second,_,.inl J.outer,J.contact⟩

omit hi in
theorem matchB_tests (C : ColorPlan G F) (S : Finset (Sym2 V)) (f g : Sym2 V) :
    C.Tests f (C.matchB S f g) := by
  intro p hp
  obtain ⟨_,_,_,J,B,_⟩ := (mem_filter.mp hp).2
  exact ⟨C.single_edge_blue h.feasible J.right J.second,_,.inl J.outer,J.contact⟩

end
end Tuza.ColorPlan

