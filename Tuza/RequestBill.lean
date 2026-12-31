import Tuza.RequestDraw

/-! # Simultaneous purchases for individual requests

The index of a charge is distinct from the physical edge that it buys.
Combining any finite family of charge accounts can only reduce the
expected size of the purchased set. -/
namespace Tuza.Requests
open Finset
open Credits (bit)
open scoped BigOperators
noncomputable section

abbrev Ledger (I Ω A : Type*) := Bool → Draw I → Ω → A
abbrev Test (I Ω : Type*) := Ledger I Ω Prop
abbrev Basket (I Ω E : Type*) := Ledger I Ω (Finset E)

variable {I Ω E : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq E]

def price (q : Ledger I Ω ℚ) :=
  116 * 𝔼 t, 𝔼 s, 𝔼 ω, q (heads t) s ω

def charge (p : Test I Ω) :=
  price (fun b s ω => bit (p b s ω))

def bill (B : Basket I Ω E) :=
  price (fun b s ω => ((B b s ω).card : ℚ))

open Classical in
def buy (p : Test I Ω) (r : E) : Basket I Ω E :=
  fun b s ω => if p b s ω then {r} else ∅

def take (P : Policy) (i : I) (A : Ω → Prop) : Test I Ω :=
  fun b s ω => P.granted b (s i) ∧ A ω

def combine {J : Type*} (S : Finset J) (B : J → Basket I Ω E) : Basket I Ω E :=
  fun b s ω => S.biUnion fun j => B j b s ω

def Hits (U R : Finset E) : Prop := ∃ e ∈ U, e ∈ R

omit [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq E] in
theorem mem_buy {p : Test I Ω} {r : E} {b : Bool} {s : Draw I} {ω : Ω}
    (h : p b s ω) : r ∈ buy p r b s ω := by simp [buy, h]

omit [Fintype I] [DecidableEq I] [Fintype Ω] in
theorem Hits.combine {J : Type*} {S : Finset J} {B : J → Basket I Ω E}
    {j : J} {b : Bool} {s : Draw I} {ω : Ω} {R : Finset E}
    (h : Hits (B j b s ω) R) (hj : j ∈ S) : Hits (combine S B b s ω) R := by
  obtain ⟨e, he, hr⟩ := h
  exact ⟨e, mem_biUnion.mpr ⟨_, hj, he⟩, hr⟩

omit [Fintype I] [DecidableEq I] [Fintype Ω] in
theorem Hits.left {A B R : Finset E} (h : Hits A R) : Hits (A ∪ B) R :=
  h.imp fun _ hx => ⟨mem_union_left _ hx.1, hx.2⟩

omit [Fintype I] [DecidableEq I] [Fintype Ω] in
theorem Hits.right {A B R : Finset E} (h : Hits B R) : Hits (A ∪ B) R :=
  h.imp fun _ hx => ⟨mem_union_right _ hx.1, hx.2⟩

theorem price_mono {p q : Ledger I Ω ℚ} (h : ∀ b s ω, p b s ω ≤ q b s ω) :
    price p ≤ price q :=
  mul_le_mul_of_nonneg_left (expect_le_expect fun _ _ =>
    expect_le_expect fun _ _ => expect_le_expect fun _ _ => h _ _ _) (by norm_num)

theorem price_add (p q : Ledger I Ω ℚ) :
    price (fun b s ω => p b s ω + q b s ω) = price p + price q := by
  simp only [price, expect_add_distrib, mul_add]

theorem price_sub (p q : Ledger I Ω ℚ) :
    price (fun b s ω => p b s ω - q b s ω) = price p - price q := by
  simp only [price, expect_sub_distrib, mul_sub]

theorem charge_take (P : Policy) (i : I) (A : Ω → Prop) :
    charge (take P i A) = P.weight * (𝔼 ω, bit (A ω)) :=
  P.grant_cost i A

theorem charge_always (A : Ω → Prop) :
    charge (I := I) (fun _ _ ω => A ω) = 116 * (𝔼 ω, bit (A ω)) := by
  simp only [charge, price, Fintype.expect_const]

theorem charge_disjoint {A B : Test I Ω} (h : ∀ b s ω, A b s ω → ¬ B b s ω) :
    charge (fun b s ω => A b s ω ∨ B b s ω) = charge A + charge B := by
  have he (b s ω) : bit (A b s ω ∨ B b s ω) = bit (A b s ω) + bit (B b s ω) := by
    by_cases ha : A b s ω
    · simp [ha, h b s ω ha]
    simp [ha]
  simp only [charge, he, price_add]

omit [DecidableEq E] in
theorem bill_buy (A : Test I Ω) (r : E) : bill (buy A r) = charge A := by
  unfold bill charge
  congr 1
  funext b s ω
  by_cases h : A b s ω <;> simp [buy, h]

theorem bill_combine {J : Type*} (S : Finset J) (B : J → Basket I Ω E) :
    bill (combine S B) ≤ ∑ j ∈ S, bill (B j) := by
  let q : Ledger I Ω ℚ := fun b s ω => ∑ j ∈ S, ((B j b s ω).card : ℚ)
  have h : bill (combine S B) ≤ price q := by
    apply price_mono
    intro b s ω
    simp only [q, combine]
    exact_mod_cast card_biUnion_le
  simpa only [q, bill, price, expect_sum_comm, mul_sum] using h

theorem bill_union (A B : Basket I Ω E) :
    bill (fun b s ω => A b s ω ∪ B b s ω) ≤ bill A + bill B := by
  unfold bill
  rw [← price_add]
  apply price_mono
  intro b s ω
  exact_mod_cast card_union_le _ _

/-- A shared account U is retained. Every other family has its own list
of charges, with no independence needed between their substitutions. -/
theorem simultaneous {J : Type*} (S : Finset J) (B : J → Basket I Ω E)
    (U : Basket I Ω E) (q : J → ℚ) (hq : ∀ j ∈ S, bill (B j) ≤ q j) :
    bill (fun b s ω => U b s ω ∪ combine S B b s ω) ≤ bill U + ∑ j ∈ S, q j ∧
    ∀ j ∈ S, ∀ b s ω R, Hits (U b s ω ∪ B j b s ω) R →
      Hits (U b s ω ∪ combine S B b s ω) R := by
  refine ⟨(bill_union _ _).trans (add_le_add le_rfl ((bill_combine _ _).trans
    (sum_le_sum hq))), ?_⟩
  rintro j hj b s ω R ⟨r, hr, he⟩
  refine ⟨r, mem_union.mpr ?_, he⟩
  exact (mem_union.mp hr).imp_right fun h => mem_biUnion.mpr ⟨_, hj, h⟩

end
end Tuza.Requests
