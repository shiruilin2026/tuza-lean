import Tuza.RequestPair
import Tuza.RequestMixedBits

/-! # Joint payment for the restricted D′ ticket

Two payment accounts are replaced by a single edge on a specified
event. The replacement is allowed to depend on the protected purchases
that remain in the cover. -/
namespace Tuza.Requests
open Finset Sym2 Tickets ColorPlan
open Credits (bit)
open scoped BigOperators
noncomputable section

section
variable {I E Ω : Type*} [DecidableEq I] [Fintype I] [Fintype Ω] [DecidableEq E]

open Classical in
def replace (P Q A : Test I Ω) (p q : E) (selected : Ledger I Ω E) : Basket I Ω E :=
  fun b s ω => if A b s ω then {selected b s ω} else buy P p b s ω ∪ buy Q q b s ω

theorem replace_bill {P Q A : Test I Ω} (p q : E) (selected : Ledger I Ω E)
    (ha : ∀ b s ω, A b s ω → P b s ω ∧ Q b s ω) :
    bill (replace P Q A p q selected) ≤ charge P + charge Q - charge A := by
  unfold bill charge
  rw [← price_add, ← price_sub]
  apply price_mono
  intro b s ω
  by_cases h : A b s ω
  · simp [replace, h, (ha b s ω h).1, (ha b s ω h).2]
  simp only [replace, ite_eq_right h, Credits.bit_no h, sub_zero]
  have he (T : Test I Ω) (r : E) : ((buy T r b s ω).card : ℚ) = bit (T b s ω) := by
    by_cases ht : T b s ω <;> simp [buy, ht]
  rw [← he P p, ← he Q q]
  exact_mod_cast card_union_le _ _

omit [DecidableEq I] [Fintype I] [Fintype Ω] in
theorem replace_hit {P Q A : Test I Ω} {p q : E} {selected : Ledger I Ω E}
    {R : Finset E} {b : Bool} {s : Draw I} {ω : Ω}
    (hn : (P b s ω ∧ p ∈ R) ∨ (Q b s ω ∧ q ∈ R))
    (ha : A b s ω → selected b s ω ∈ R) :
    Hits (replace P Q A p q selected b s ω) R := by
  unfold replace
  split
  · exact ⟨_, mem_singleton_self _, ha ‹_›⟩
  rcases hn with ⟨h, hp⟩|⟨h, hq⟩
  · exact ⟨_, mem_union_left _ (mem_buy h), hp⟩
  exact ⟨_, mem_union_right _ (mem_buy h), hq⟩

end

variable {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
  {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {b x a y z : V}
  {e f r : Sym2 V} {side : Bool}

def baseTake (I : Type*) (b x a z : V) (side : Bool) : Test I (V → Bool) :=
  fun coin _ c => joint b a x c ∨ coin = true ∧ lightOn b x z side c

theorem base_charge (I : Type*) [DecidableEq I] [Fintype I]
    (J : C.TicketUse b x a) (L : Light C b x z side) (h : IsFeasible (triangles G) F)
    (hz : z ≠ a) : charge (baseTake I b x a z side) = 38 := by
  unfold charge price baseTake
  simp only [Fintype.expect_const]
  rw [branches (fun coin => 𝔼 c, bit (joint b a x c ∨ coin = true ∧ lightOn b x z side c))]
  simp only [true_and, Bool.false_eq_true, false_and, or_false]
  change 72 * mass (fun c => joint b a x c ∨ lightOn b x z side c) +
    44 * mass (joint b a x) = 38
  rw [union_mass J L h hz, base_mass J h]
  norm_num

/-- All three local duties. The light use makes no claim on tails.
The other branch of the permission split protects A on its complement. -/
def Duties (B : Finset (Sym2 V)) (b x a z : V) (e f r : Sym2 V) (side : Bool)
    (coin : Bool) (c : V → Bool) (pay : Prop) :=
  (joint b a x c → Hits B (tri b x a)) ∧
  (coin = true → lightOn b x z side c → Hits B (tri b x z)) ∧
  (pay → act e f c → Hits B {e, f, r})

def ordinaryBuy (b x a z : V) (e f r : Sym2 V) (side : Bool) (N : Neighbor)
    (i : I) : Purchase I V :=
  fun coin s c => buy (baseTake I b x a z side) s(b,x) coin s c ∪
    direct (restricted N) i e f r coin s c

omit [DecidableEq I] [Fintype I] [Fintype V] in
theorem ordinary_hits (N : Neighbor) (i : I) (coin : Bool) (s : Draw I) (c : V → Bool) :
    Duties (ordinaryBuy b x a z e f r side N i coin s c) b x a z e f r side coin c
      ((restricted N).policy.granted coin (s i)) := by
  refine ⟨fun hj => ⟨_, mem_union_left _ (mem_buy (.inl hj)), by simp [tri]⟩,
    fun hc hk => ⟨_, mem_union_left _ (mem_buy (.inr ⟨hc, hk⟩)), by simp [tri]⟩,
    fun hp ha => ⟨_, mem_union_right _ (mem_buy ⟨hp, ha⟩), by simp⟩⟩

/-- The actual light and D′ account costs, including the case of half
permission on heads for a long M designation. -/
theorem ordinary_budget (h : IsFeasible (triangles G) F) (D : C.ShortMixed b x a y e f r)
    (L : Light C b x z side) (hz : z ≠ a) (N : Neighbor) (i : I)
    (hc : (restricted N).cost ≤ 43 / 4) :
    bill (ordinaryBuy b x a z e f r side N i) + (restricted N).transfer ≤
      14 + 28 + 27/4 := by
  have hb := bill_union (buy (baseTake I b x a z side) s(b,x))
    (direct (restricted N) i e f r)
  rw [bill_buy, base_charge I D.toTicketUse L h hz] at hb
  unfold ordinaryBuy
  linarith only [hc, hb, direct_bill (D.triangle h) (restricted N) i]

/-- The same template implements both the tails and the fresh-bit rule. -/
def saveEvent (b x a z : V) (e f : Sym2 V) (side : Bool) (P : Policy) (i : I) :
    Test I (V → Bool) :=
  fun coin s c => P.granted coin (s i) ∧ overlap b x a e f c ∧
    (coin = true → ¬ lightOn b x z side c)

def merged (b x a z : V) (e f q u : Sym2 V) (side : Bool) (P : Policy) (i : I) :
    Purchase I V :=
  replace (baseTake I b x a z side) (take P i (act e f))
    (saveEvent b x a z e f side P i) s(b,x) u (fun _ _ _ => q)

omit [DecidableEq I] [Fintype I] [Fintype V] in
theorem merged_hits {q : Sym2 V} (hq : q ∈ ({e, f, r} : Finset _)) (hq' : q ∈ tri b x a)
    {u : Sym2 V} (hu : u ∈ ({e, f, r} : Finset _))
    (P : Policy) (i : I) (coin : Bool) (s : Draw I) (c : V → Bool) :
    Duties (merged b x a z e f q u side P i coin s c) b x a z e f r side coin c
      (P.granted coin (s i)) := by
  unfold merged
  exact ⟨fun hj => replace_hit (.inl ⟨.inl hj, by simp [tri]⟩) (fun _ => hq'),
    fun hc hk => replace_hit (.inl ⟨.inr ⟨hc, hk⟩, by simp [tri]⟩)
      (fun he => (he.2.2 hc hk).elim),
    fun hp ha => replace_hit (.inr ⟨⟨hp, ha⟩, hu⟩) (fun _ => hq)⟩

theorem merged_bill (h : IsFeasible (triangles G) F) (D : C.ShortMixed b x a y e f r)
    (L : Light C b x z side) (hz : z ≠ a) (q u : Sym2 V) (P : Policy) (i : I) :
    bill (merged b x a z e f q u side P i) ≤
      38 + P.weight / 4 - charge (saveEvent b x a z e f side P i) := by
  unfold merged
  refine (replace_bill _ _ _ (fun _ _ _ h => ⟨.inl h.2.1.1, h.1, h.2.1.2⟩)).trans ?_
  rw [base_charge I D.toTicketUse L h hz, charge_take]
  change 38 + P.weight * mass (act e f) - _ ≤ _
  rw [activation (D.triangle h)]
  exact le_of_eq (by ring)

end
end Tuza.Requests
