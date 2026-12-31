import Tuza.ScarceBatch
import Tuza.ChargeLocal

/-! # Locality of every registered base ticket on heads

An ordinary small ticket reads the two base endpoints, at most eight
named users and a conditional probe for each of them. In the mixed
case one user has two additional bits and lacks a conditional probe.
A large ticket only tests the crossing of its base.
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


open Tickets
variable {D : Tickets.Tests V} (P : C.TicketPortfolio D)

namespace TicketPortfolio

def specialBits : Finset V :=
  if hz : P.Z.Nonempty then {P.Y hz.choose,P.W hz.choose} else ∅

def readsBits : Finset V :=
  {D.b,D.x} ∪ P.users ∪ ((P.L ∪ P.M).image D.tip ∪ P.specialBits)

theorem bits_count (hn : ¬9 ≤ P.count) : P.readsBits.card ≤ 19 := by
  have hx := P.users_card
  have hu := card_union_le ({D.b,D.x} : Finset V) P.users
  have hb := (card_le_two : ({D.b,D.x} : Finset V).card ≤ 2)
  have ht := card_union_le ((P.L ∪ P.M).image D.tip) P.specialBits
  have hl := (card_image_le (s := P.L ∪ P.M) (f := D.tip)).trans (card_union_le P.L P.M)
  have hz : P.specialBits.card ≤ P.Z.card + 1 := by
    unfold specialBits
    split
    · rename_i hZ
      exact card_le_two.trans (by have := card_pos.mpr hZ; omega)
    simp
  unfold count at hn hx
  exact (card_union_le _ _).trans (by omega)

theorem event_bits (c d : V → Bool) (he : ∀ v ∈ P.readsBits, c v = d v) :
    P.event true c ↔ P.event true d := by
  have hb := he D.b (by simp [readsBits])
  have hx := he D.x (by simp [readsBits])
  have hc : D.cross c ↔ D.cross d := by simp [Tests.cross,spin,hb,hx]
  have ha (a) (h : a ∈ P.users) : D.active a c ↔ D.active a d := by
    simp [Tests.active,spin,hb,he a (by simp [readsBits,h])]
  have hs : (∃ a ∈ P.singles true, D.need a c) ↔ ∃ a ∈ P.singles true, D.need a d := by
    apply exists_congr
    intro a
    apply and_congr_right
    intro h
    change a ∈ P.L ∪ P.M at h
    have ht := he (D.tip a) (by
      exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ h)))
    exact and_congr (ha a (mem_union_left _ (mem_union_left _ h))) (by
      simp [Tests.extra, spin, ht, hb])
  have hu (X : Finset V) (hX : X ⊆ P.Z ∪ P.I) :
      D.pay (P.singles true) (P.unconditional X true) c ↔
        D.pay (P.singles true) (P.unconditional X true) d := by
    refine and_congr hc (or_congr hs (exists_congr fun a => and_congr_right fun h => ha a ?_))
    rcases mem_union.mp (show a ∈ X ∪ P.B from h) with h|h
    · exact mem_union_right _ (hX h)
    exact mem_union_left _ (mem_union_right _ h)
  unfold event
  split
  · exact hc
  split
  · rename_i hz
    have hm : D.discount hz.choose (P.Y hz.choose) (P.W hz.choose) (P.T hz.choose) c ↔
        D.discount hz.choose (P.Y hz.choose) (P.W hz.choose) (P.T hz.choose) d := by
      have hy := he (P.Y hz.choose) (mem_union_right _ (mem_union_right _
        (by simp [specialBits,hz])))
      have hw := he (P.W hz.choose) (mem_union_right _ (mem_union_right _
        (by simp [specialBits,hz])))
      refine and_congr hc (and_congr (ha _ (mem_union_right _ (mem_union_left _ hz.choose_spec))) ?_)
      simp [spin,hb,hy,hw]
    refine and_congr hc (or_congr hs (exists_congr fun a => and_congr_right fun h =>
      and_congr (ha a ?_) (or_congr Iff.rfl (not_congr hm))))
    rcases mem_union.mp (show a ∈ (P.Z ∪ P.I) ∪ P.B from h) with h|h
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_union_right _ h)
  split
  · exact hu _ (empty_subset _)
  split
  · exact hu _ (empty_subset _)
  exact hu _ subset_union_right

theorem reads : Cut.Reads 19 (P.edges true) := by
  by_cases h : 9 ≤ P.count
  · refine ⟨{D.b,D.x},card_le_two.trans (by decide),fun c d he => ?_⟩
    simp [edges,event,h,Tests.cross,spin,he D.b (by simp),he D.x (by simp)]
  refine ⟨_,P.bits_count h,fun c d he => ?_⟩
  simp only [edges,P.event_bits c d he]

end TicketPortfolio

theorem Register.heads_integer (R : C.Register) (hv : IsFeasible (triangles G) F) :
    Cut.IntegerBill 19 C.release.card (fun x => ((R.edges true (Cut.color x)).card : ℝ)) := by
  have hh := Cut.IntegerBill.sum_cards univ (fun i => (R.portfolio i).edges true)
    (fun i _ => (R.portfolio i).reads.map Finset.card)
  simpa only [R.edges_card hv,Nat.cast_sum,card_univ,Fintype.card_coe] using hh

variable {K : C.BlockKit}

theorem WeakBatch.local_heads (A : WeakBatch K) (R : C.Register) (π : Order V)
    (h : IsOptimal (triangles G) F) :
    Cut.Counts 19 (packingNumber G + (C.release.card : ℝ))
      (fun c => A.heads π c ∪ R.edges true c)
      (fun c => ((A.heads π c).card : ℝ) + (R.edges true c).card) := by
  refine ⟨fun c => by exact_mod_cast card_union_le _ _,?_⟩
  exact (A.heads_integer h π).add (R.heads_integer h.feasible)


end
end Tuza.ColorPlan

