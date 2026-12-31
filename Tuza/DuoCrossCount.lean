import Tuza.DuoCross

/-! # At most two expensive triples per individual released base -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {α x y z w u v : V}


namespace RegularIndex
open scoped Classical
variable (X : C.RegularIndex)

def crossedSites : SiteSet F := univ.filter fun i => C.CrossedPair (X.entry i)

def crossedOn (a : Sym2 V) :=
  X.crossedSites.filter fun i => C.DuoCross (X.entry i) a

theorem crossed_description (hm : i ∈ X.crossedOn a) :
    C.CrossedPair (X.entry i) ∧ C.DuoCross (X.entry i) a :=
  ⟨(mem_filter.mp (mem_filter.mp hm).1).2,(mem_filter.mp hm).2⟩

include h

theorem crossed_same (a : Sym2 V) (e : Sym2 V) :
    ((X.crossedOn a).filter fun i => e ∈ X.entry i).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro i hi j hj
  exact X.entry.injective (singleton_injective (h.feasible.owner (X.entry_single i)
    (X.entry_single j) (by simpa using (mem_filter.mp hi).2 : e ∈ support {X.entry i})
      (by simpa using (mem_filter.mp hj).2)))

include hi

theorem crossed_four (a : Sym2 V) : (X.crossedOn a).card ≤ 4 := by
  by_cases hb : (X.crossedOn a).Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hb]
  obtain ⟨i,hm⟩ := hb
  obtain ⟨_,b,H,_⟩ := X.crossed_description hm
  let owners (z : V × V) := (X.crossedOn a).filter fun j => s(z.1,z.2) ∈ X.entry j
  let A := a.toFinset ×ˢ b.toFinset
  have hsub : X.crossedOn a ⊆ A.biUnion owners := by
    intro j hj
    obtain ⟨_,b',J,x,hx,y,hy,hs⟩ := X.crossed_description hj
    obtain rfl := H.unique h hi J
    exact mem_biUnion.mpr ⟨(x,y),mem_product.mpr ⟨by simpa using hx,by simpa using hy⟩,
      mem_filter.mpr ⟨hj,hs⟩⟩
  have bound (u : Sym2 V) : u.toFinset.card ≤ 2 := by rw [Sym2.card_toFinset]; split <;> decide
  have hh : A.card ≤ 4 := by
    unfold A
    rw [card_product]
    exact Nat.mul_le_mul (bound a) (bound b)
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have hm : (∑ z ∈ A, (owners z).card) ≤ ∑ _z ∈ A, 1 :=
    sum_le_sum fun z _ => X.crossed_same h a s(z.1,z.2)
  simpa using hm.trans (show (∑ _z ∈ A, 1) ≤ 4 by simpa using hh)

theorem crossed_count : X.crossedSites.card ≤ 2 * C.release.card := by
  have hn : ∀ i ∈ X.crossedSites,
      2 ≤ ((releasedEdges C).filter (C.DuoCross (X.entry i))).card :=
    fun i hi' => ((mem_filter.mp hi').2 : C.CrossedPair _).crosses h hi (X.entry_single i)
  have hsum : (∑ i ∈ X.crossedSites, ((releasedEdges C).filter (C.DuoCross (X.entry i))).card) =
      ∑ a ∈ releasedEdges C, (X.crossedOn a).card := by
    simp only [crossedOn,card_filter]
    rw [sum_comm]
  have hh := (sum_le_sum hn).trans (hsum.le.trans
    (sum_le_sum (fun a _ => X.crossed_four h hi a)))
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hh
  have hc := released_card h C
  omega

end RegularIndex
end
end Tuza.ColorPlan
