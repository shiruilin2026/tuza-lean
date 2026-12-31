import Tuza.DuoCheapChoices

/-! # At most eight unresolved duos per scarce site -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n b' l' s' : Sym2 V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
variable {α x y z w u v : V}


namespace RegularIndex
variable (X : C.RegularIndex)

def duoOpponents : SiteSet F := univ.filter fun i => ∃ j, C.DuoOpposed (X.entry i) (X.entry j)

include h hi

theorem duo_base_two (p a : Sym2 V) :
    (univ.filter fun i => C.DuoBaseHit (X.entry i) p a).card ≤ 2 := by
  let Z := univ.filter fun i => C.DuoBaseHit (X.entry i) p a
  by_cases hz : Z.Nonempty
  case neg => change Z.card ≤ _; simp [not_nonempty_iff_eq_empty.mp hz]
  obtain ⟨i,hm⟩ := hz
  obtain ⟨hne,b,H,u,hu,hup,_⟩ := (mem_filter.mp hm).2
  let A (v : V) := Z.filter fun j => s(u,v) ∈ X.entry j
  have hsub : Z ⊆ b.toFinset.biUnion A := by
    intro j hj
    obtain ⟨_,b',J,x,hx,hxp,y,hy,hs⟩ := (mem_filter.mp hj).2
    obtain rfl := H.unique h hi J
    have hxu : x = u := by
      obtain ⟨z,rfl⟩ := mk_from_mem hu
      obtain ⟨w,rfl⟩ := mk_from_mem hup
      rw [Sym2.mem_iff] at hx hxp
      grind only
    exact mem_biUnion.mpr ⟨y,by simpa using hy,mem_filter.mpr ⟨hj,hxu ▸ hs⟩⟩
  have hA (v : V) : (A v).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    exact X.entry.injective (singleton_injective (h.feasible.owner (X.entry_single i)
      (X.entry_single j) (by simpa using (mem_filter.mp hi).2 : s(u,v) ∈ support {X.entry i})
        (by simpa using (mem_filter.mp hj).2)))
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have hh := sum_le_sum (s:=b.toFinset) (fun v _ => hA v)
  refine hh.trans ?_
  rw [sum_const,smul_eq_mul,mul_one,Sym2.card_toFinset]
  split <;> decide

theorem duo_through_four (T : Edges V) (p k b s : Sym2 V) (hl : C.Calls b' l) :
    (univ.filter fun i => C.DuoThrough (X.entry i) T p k b s l).card ≤ 4 := by
  let A := univ.filter fun i => ∃ e, C.PriorityJoin T (X.entry i) p e s
  let B := univ.filter fun i => C.DuoBaseHit (X.entry i) p b
  let D := univ.filter fun i => C.DuoRedHit (X.entry i) k s l
  have ha : A.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨_,H⟩ := (mem_filter.mp hi).2
    obtain ⟨_,J⟩ := (mem_filter.mp hj).2
    exact X.entry.injective (H.same_neighbor h J).1
  have hd : D.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi' j hj
    exact X.entry.injective (DuoRedHit.unique h hi (X.entry_single i)
      (X.entry_single j) hl (mem_filter.mp hi').2 (mem_filter.mp hj).2)
  have he : (univ.filter fun i => C.DuoThrough (X.entry i) T p k b s l) = A ∪ (B ∪ D) := by
    ext i
    simp only [A,B,D,mem_filter,mem_union,mem_univ,true_and]
    rfl
  rw [he]
  exact (card_union_le _ _).trans (Nat.add_le_add ha
    ((card_union_le _ _).trans (Nat.add_le_add (X.duo_base_two h hi p b) hd)))

theorem duo_opposed_eight (T : Edges V) :
    (univ.filter fun i => C.DuoOpposed (X.entry i) T).card ≤ 8 := by
  let Z := univ.filter fun i => C.DuoOpposed (X.entry i) T
  by_cases hz : Z.Nonempty
  case neg => change Z.card ≤ _; simp [not_nonempty_iff_eq_empty.mp hz]
  obtain ⟨i,hm⟩ := hz
  obtain ⟨p,k,b,l,s,m,b',l',s',_,hp,B,D,hap⟩ := DuoOpposed.witness h hi (mem_filter.mp hm).2
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add
    (X.duo_through_four h hi T p k b s D.call) (X.duo_through_four h hi T p m b' s' B.call)))
  intro j hj
  have HH := DuoOpposed.through h hi (mem_filter.mp hj).2 B D hp hap
  simpa only [mem_union,mem_filter,mem_univ,true_and] using HH

theorem duo_opponent_count :
    X.duoOpponents.card ≤ 8 * (X.reserveSites \ X.givers).card := by
  let R := X.reserveSites \ X.givers
  let Z (j) := univ.filter fun i => C.DuoOpposed (X.entry i) (X.entry j)
  have hs : X.duoOpponents ⊆ R.biUnion Z := by
    intro i hi'
    obtain ⟨j,H⟩ := (mem_filter.mp hi').2
    have hj : X.entry j ∈ C.scarceSites := by
      obtain ⟨_,_,_,_,_,_,_,hS,_⟩ := H
      exact hS
    refine mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨?_,fun hg => (mem_filter.mp hg).2.1 hj⟩,
      mem_filter.mpr ⟨mem_univ _,H⟩⟩
    rw [reserveSites,X.retained_eq_claimPending h hi]
    exact mem_sdiff.mpr ⟨mem_univ _,fun hu => X.outside_scarce _
      (X.pending_smaller (X.page_pending_sub (X.claim_pending_sub hu))) hj⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (s := R) (fun j _ => X.duo_opposed_eight h hi (X.entry j))).trans ?_
  rw [sum_const,smul_eq_mul,mul_comm]

end RegularIndex
end
end Tuza.ColorPlan
