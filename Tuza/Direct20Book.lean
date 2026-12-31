import Tuza.Direct20Policy
import Tuza.Close18Reduced

/-! ## Sections 18–20. Preparing the priority sheet

The light tickets are fixed before the D′ discounts are computed.
If the only incoming red at C with four or more options has a restricted
price, the ordinary site can then be removed without changing any ticket.
Its 86 units and the 12-unit price of the request are both returned. -/
namespace Tuza.ColorPlan.RegularIndex.Draft14.Direct20
open Finset Sym2 FullCut Tuza.Requests
open Credits (bit)
open Credits.Priority (key wins_pair)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {K : C.BlockKit} {P : X.Plans}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {S T W Z : Edges V} {e f g p r k t : Sym2 V} {i j : Fin (singleCount F)}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {w : JointDraw V} {s : Coin V}

variable (D : Policy X)

structure Book (h : IsOptimal (triangles G) F) (K : C.BlockKit) (P : X.Plans) where
  B : D.Y.Shared h D.L D.M D.pre X P D.Q K
  tails : B.BasicTail
  clear : B.clear
  tickets : ∀ a : C.scarceSites, C.TicketSite a.val
  contacts : ∀ a, (tickets a).contacts = (B.rule a).lights
  roles : ∀ a, (tickets a).DuoRoles
  total : ∀ a, (tickets a).fee = (B.rule a).lights.card * (27/4)
  due : ∀ a σ c T, T ∈ (B.rule a).lights → ¬K.secured true σ c T → (tickets a).Due T true c

include h hi in
theorem prepare (K : C.BlockKit) (P : X.Plans) : Nonempty (Book D h K P) := by
  obtain ⟨B,hb,he⟩ := D.Y.external_clear h hi D.L D.M D.pre X P D.Q K
    X.short_external D.normalized D.valid
  choose T ht hr hf hd using fun a =>
    TicketSite.light_receipt h.feasible (D.Y.face a).single (B.rule a).light
  exact ⟨⟨B,hb,he,T,ht,hr,hf,fun a => hd a K⟩⟩

namespace Book
variable {D h} (R : Book D h K P)
    {A : Finset C.scarceSites} {a : C.scarceSites} {π : Order V}

def fees : ℝ := ((∑ a, (R.tickets a).fee : ℚ) : ℝ)

theorem light (a : C.scarceSites) (j : (R.tickets a).contacts) :
    ((R.tickets a).request j).role = .light := by
  have hsum : ∑ k : (R.tickets a).contacts, ((R.tickets a).request k).role.rate =
      ∑ _ : (R.tickets a).contacts, (27/4 : ℚ) := by
    rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    conv_rhs => rw [R.contacts]
    exact R.total a
  rcases (R.roles a j).1 with he|he
  · exact he
  have hlt := sum_lt_sum (s := univ)
    (f := fun k : (R.tickets a).contacts => ((R.tickets a).request k).role.rate)
    (g := fun _ => (27/4 : ℚ))
    (fun k _ => by rcases (R.roles a k).1 with hh|hh <;> norm_num [hh,TicketRole.rate])
    ⟨j,mem_univ _,by norm_num [he,TicketRole.rate]⟩
  exact (hlt.ne hsum).elim

theorem deleted (ha : D.permitted A) :
    ∀ i ∈ A, R.B.batch.price i = 98 ∧ (R.B.batch.rule i).lights = ∅ :=
  fun i hm => R.clear i (ha i hm).1 (ha i hm).2

theorem no_tickets (ha : D.permitted A) (hm : a ∈ A) : (R.tickets a).contacts = ∅ :=
  (R.contacts a).trans (R.deleted ha a hm).2

def buy (A : Finset C.scarceSites) := R.B.batch.reduced A
def tally (A : Finset C.scarceSites) := R.B.batch.reducedBill A

theorem bound (A : Finset C.scarceSites) (π : Order V) :
    C.MarkBound (R.buy A π) (R.tally A π) 9 C.scarceSites.card :=
  R.B.batch.reduced_bound A π

theorem weight (ha : D.permitted A) :
    (𝔼 π, C.tallyWeight (R.tally A π)) + R.fees + 98 * A.card ≤ ∑ i, (R.B.price i : ℝ) := by
  let B := R.B.batch
  have he (π : Order V) :
      C.tallyWeight (R.tally A π) = ((∑ i, markBill (C := C) (B.piece A i π) : ℚ) : ℝ) := by
    unfold tally WeakBatch.reducedBill
    rw [C.tally_sum (fun i b σ c => (B.piece A i π b σ c).card),Rat.cast_sum]
    exact sum_congr rfl fun i _ => C.tally_exact _
  have hh (i : C.scarceSites) :
      (𝔼 π, markBill (C := C) (B.piece A i π)) + (R.tickets i).fee +
        (if i ∈ A then 98 else 0) ≤ R.B.price i := by
    rw [R.total,mul_comm]
    exact B.piece_price A (R.deleted ha) i
  have ht := sum_le_sum (s := univ) fun i _ => hh i
  rw [sum_add_distrib,sum_add_distrib,←expect_sum_comm,←sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm _ (98 : ℚ)] at ht
  simp_rw [he]
  convert (Rat.cast_le (K := ℝ)).mpr ht using 1 <;> simp only [fees,Fintype.expect_eq_sum_div_card,Rat.cast_sum,Rat.cast_div,Rat.cast_natCast,Rat.cast_mul,Rat.cast_add,Rat.cast_ofNat] <;> rfl

theorem price (ha : D.permitted A) :
    (𝔼 π, C.tallyWeight (R.tally A π)) + R.fees + 98 * A.card +
      X.totalOrders P (D.Y.orders X D.Q h.feasible) +
      (∑ T ∈ X.shortMembers, D.L.budget D.prepaid T) ≤
    86 * C.scarceSites.card + 86 * X.shortMembers.card + D.priceK + D.Y.revenue D.Q := by
  have hp := R.B.paid
  rw [D.priceK_eq] at hp
  rw [Policy.prepaid]
  linarith only [R.weight ha,hp]

end Book
end
end Tuza.ColorPlan.RegularIndex.Draft14.Direct20
