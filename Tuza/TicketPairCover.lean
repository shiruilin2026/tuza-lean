import Tuza.TicketSubstitution
import Tuza.RequestBill

/-! # Actual request payments with cancellations for paired users

Each cancellation has its own charge. Even when both users are
individuals, or their selected edges coincide, a cancellation requires
only that the common request be inactive and the user's base be paid.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets Tuza.Requests
open Credits (bit)
open scoped BigOperators
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {D : Tickets.Tests V} {r u w v z y d a : V} {t t' : Bool} {e f e' f' : Sym2 V}

abbrev RequestEdges (I V : Type*) := Basket I (V → Bool) (Sym2 V)

def TicketPortfolio.skip (P : C.TicketPortfolio D) (a : V) : Test I (V → Bool) :=
  fun b _ c => D.cancel (P.singles b) (P.unconditional ∅ b) a (P.Y a) (P.T a) c

theorem TicketPortfolio.skip_cost (P : C.TicketPortfolio D) (a : V) :
    charge (I := I) (P.skip a) = D.saved P.L P.M P.B a (P.Y a) (P.T a) := by
  simp only [charge,price,skip,Fintype.expect_const]
  rw [branches (fun b => 𝔼 c,
    bit (D.cancel (P.singles b) (P.unconditional ∅ b) a (P.Y a) (P.T a) c))]
  rfl

private theorem price_after (E : Event V) (X : Test I (V → Bool)) (q : Sym2 V)
    (hx : ∀ b s c, X b s c → E c) :
    bill (buy (fun b s c => E c ∧ ¬ X b s c) q) = 116 * mass E - charge X := by
  have he (b s c) : bit (E c ∧ ¬ X b s c) = bit (E c) - bit (X b s c) := by
    by_cases hp : X b s c
    · simp [hp,hx b s c hp]
    simp [hp]
  rw [bill_buy]
  unfold charge
  simp only [he,price_sub]
  exact congrArg (fun x => x - charge X) (charge_always (I := I) E)

namespace RequestPair
variable (R : C.RequestPair r u w v z) (h : IsOptimal (triangles G) F)
    (A : C.PairSide r u w v y t e f) (B : C.PairSide r w u z d t' e' f')
    (X Y : Test I (V → Bool))
    (hx : ∀ b s c, X b s c → Simultaneous c e f ∧ ¬joint r u w c)
    (hy : ∀ b s c, Y b s c → Simultaneous c e' f' ∧ ¬joint r u w c)

include R h A hx

theorem mixed_cover :
    ∃ T ∈ C.baseTriangles e, f ∈ T ∧ ∃ U : RequestEdges I V,
      bill U + charge X = 29 + 29/2 ∧
      ∀ b s c, (joint r u w c → Hits (U b s c) (tri r u w)) ∧
        (Simultaneous c e f → X b s c ∨ Hits (U b s c) T) := by
  obtain ⟨T,hT,hf,q,hq,hq'⟩ := A.share h.feasible
  refine ⟨T,hT,hf,buy (fun b s c => (Simultaneous c e f ∨ joint r u w c) ∧ ¬ X b s c) q,
    ?_,fun b s c => ⟨fun hu => ⟨q,mem_buy ⟨.inr hu,fun hk => (hx b s c hk).2 hu⟩,hq⟩,?_⟩⟩
  · rw [price_after _ X q (fun b s c hh => .inl (hx b s c hh).1)]
    linarith only [R.mixed_price h A]
  intro hu
  exact or_iff_not_imp_left.mpr fun hn => ⟨q,mem_buy ⟨.inl hu,hn⟩,hq'⟩

include B hy

theorem individual_cover :
    ∃ T ∈ C.baseTriangles e, f ∈ T ∧ ∃ T' ∈ C.baseTriangles e', f' ∈ T' ∧
      ∃ U : RequestEdges I V, bill U + charge X + charge Y ≤ 261/8 + 261/8 ∧
      ∀ b s c, (joint r u w c → Hits (U b s c) (tri r u w)) ∧
        (Simultaneous c e f → X b s c ∨ Hits (U b s c) T) ∧
        (Simultaneous c e' f' → Y b s c ∨ Hits (U b s c) T') := by
  obtain ⟨T,hT,hf,q,hq,hq'⟩ := A.share h.feasible
  obtain ⟨S,hS,hf',p,hp,hp'⟩ := B.share h.feasible
  rw [tri_swap_last] at hp
  let L := buy (fun b s c => Simultaneous c e f ∧ ¬ X b s c) q
  let M := buy (fun b s c => Simultaneous c e' f' ∧ ¬ Y b s c) p
  let E := fun c => (joint r u w c ∧ ¬Simultaneous c e f) ∧ ¬Simultaneous c e' f'
  let K : RequestEdges I V := buy (fun _ _ c => E c) q
  let U := fun b s c => (L b s c ∪ M b s c) ∪ K b s c
  refine ⟨T,hT,hf,S,hS,hf',U,?_,fun b s c => ⟨?_,?_,?_⟩⟩
  · have hk : bill K = 116 * (1/16) := by
      unfold K
      rw [bill_buy,charge_always]
      exact congrArg (fun x : ℚ => 116 * x) (R.neither h A B)
    have hl : bill L = 116 * (1/4) - charge X := by
      unfold L
      rw [price_after _ X q (fun b s c hh => (hx b s c hh).1),A.mass_addition h.feasible]
    have hm : bill M = 116 * (1/4) - charge Y := by
      unfold M
      rw [price_after _ Y p (fun b s c hh => (hy b s c hh).1),B.mass_addition h.feasible]
    have hu : bill U ≤ bill L + bill M + bill K :=
      (bill_union _ _).trans (add_le_add (bill_union L M) le_rfl)
    linarith only [hk,hl,hm,hu]
  · intro hu
    by_cases hl : Simultaneous c e f
    · exact ⟨q,mem_union_left _ (mem_union_left _
        (mem_buy ⟨hl,fun hk => (hx b s c hk).2 hu⟩)),hq⟩
    by_cases hm : Simultaneous c e' f'
    · exact ⟨p,mem_union_left _ (mem_union_right _
        (mem_buy ⟨hm,fun hk => (hy b s c hk).2 hu⟩)),hp⟩
    exact ⟨q,mem_union_right _ (mem_buy ⟨⟨hu,hl⟩,hm⟩),hq⟩
  · intro hu
    exact or_iff_not_imp_left.mpr fun hn => ⟨q,mem_union_left _
      (mem_union_left _ (mem_buy ⟨hu,hn⟩)),hq'⟩
  intro hu
  exact or_iff_not_imp_left.mpr fun hn => ⟨p,mem_union_left _
    (mem_union_right _ (mem_buy ⟨hu,hn⟩)),hp'⟩

end RequestPair
end
end Tuza.ColorPlan
