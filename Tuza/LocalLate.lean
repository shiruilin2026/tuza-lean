import Tuza.LocalRestricted
import Tuza.LocalParity

/-! # Local prices for the late short lists (§§19 and 21)

The head offer and its complement test the same two parities. A large
shared red is bought on every agreement of its endpoints. -/

namespace Tuza.Requests
open Finset Sym2 Tickets ColorPlan
open scoped BigOperators
noncomputable section
variable {I J V : Type*}
  {G : SimpleGraph V} {b x a y z : V} {e f g r p q : Sym2 V} {side : Bool}

theorem Offer.own_local (x : Offer) (i : I) (e f : Sym2 V) (s : Draw I) :
    Cut.Reads 4 (x.own i e f true s) :=
  direct_local ⟨x.policy, 0⟩ i s e f e

theorem Offer.other_local (x : Offer) (i : I) (e f : Sym2 V) (s : Draw I) :
    Cut.Reads 4 (x.other i e f true s) :=
  buy_local ((act_local e f).map (fun p => true = true ∧ ¬x.policy.granted true (s i) ∧ p)) f

theorem longI_local (I : Type*) (e p : Sym2 V) (s : Draw I) :
    Cut.Reads 4 (longI I e p true s) :=
  buy_local (act_local e p) e

theorem twoRed_local (I : Type*) (e f g l r : Sym2 V) (s : Draw I) :
    Cut.Reads 8 (twoRed I e f g l r true s) :=
  buy_local ((act_local e f).pair (act_local g l) Or) r

theorem oneRed_local (N : Neighbor) (i : I) (e f g l r : Sym2 V) (s : Draw I) :
    Cut.Reads 8 (oneRed N i e f g l r true s) :=
  buy_local ((act_local e f).pair (act_local g l) (fun a b =>
    a ∨ (remaining N).policy.granted true (s i) ∧ b ∧ ¬a)) r

theorem Gpayment_local (I : Type*) (e p q t : Sym2 V) (marked : Bool) (s : Draw I) :
    Cut.Reads 8 (Gpayment I e p q t marked true s) := by
  classical
  apply (act_local e p).by_two (act_local e q)
  intro c d ha hb
  have hg : Gsecond q e marked true c ↔ Gsecond q e marked true d := by
    simp only [Gsecond, hb]
  simp only [Gpayment, ha, hg]

variable [DecidableEq V]
theorem Four.pay_local (x y z u v w : V) :
    Cut.Reads 6 (pay x y z u v w) := by
  classical
  refine ⟨[x, y, z, u, v, w].toFinset, (List.toFinset_card_le _).trans (by simp), ?_⟩
  intro c d h
  have hf : Ftest x z u v w c ↔ Ftest x z u v w d := by
    simp [Ftest, anyAct, act, Simultaneous, h x (by simp), h z (by simp), h u (by simp),
      h v (by simp), h w (by simp)]
  have hh : Htest x y v w c ↔ Htest x y v w d := by
    simp [Htest, act, Simultaneous, h x (by simp), h y (by simp), h v (by simp), h w (by simp)]
  have hg : Gtest y z u c ↔ Gtest y z u d := by
    simp [Gtest, act, Simultaneous, h y (by simp), h z (by simp), h u (by simp)]
  have ha (a b e f) : pattern x y z u v w a b e f c ↔ pattern x y z u v w a b e f d := by
    simp [pattern, spin, h x (by simp), h y (by simp), h z (by simp), h u (by simp),
      h v (by simp), h w (by simp)]
  simp only [pay, old, first, second, ha, normal, hf, hh, hg]

def localRed (I : Type*) (a u : V) (S : Finset J) (l m : J → V) : Purchase I V :=
  if 3 ≤ S.card then buy (fun _ _ c => spin a u true c) s(a, u)
  else grouped I a u S l m

theorem localRed_reads (I : Type*) (a u : V) (S : Finset J) (l m : J → V) (s : Draw I) :
    Cut.Reads 6 (localRed I a u S l m true s) := by
  classical
  unfold localRed
  split
  · apply buy_local
    exact ⟨{a, u}, card_le_two.trans (by decide), fun c d h => by simp [spin, h a (by simp),
      h u (by simp)]⟩
  rename_i hn
  apply buy_local
  refine ⟨insert a (insert u (tips S l m)), ?_, fun c d h => ?_⟩
  · have := card_insert_le a (insert u (tips S l m))
    have := card_insert_le u (tips S l m)
    have := tips_size S l m
    omega
  apply propext
  exact exists_congr fun i => and_congr_right fun hi => by
    simp [onRed, spin, h a (by simp), h u (by simp), h i (by simp [hi])]

theorem localRed_hits {a u : V} {S : Finset J} {l m : J → V} {j : J} (hj : j ∈ S)
    (coin : Bool) (s : Draw I) (c : V → Bool)
    (ha : act s(l j, a) s(l j, u) c ∨ act s(m j, a) s(m j, u) c) :
    Hits (localRed I a u S l m coin s c) (tri (l j) a u) ∧
    Hits (localRed I a u S l m coin s c) (tri (m j) a u) := by
  unfold localRed
  split
  · rw [act_label, act_label] at ha
    have hs : spin a u true c := ha.elim And.left And.left
    exact ⟨⟨_, mem_buy hs, by simp [tri]⟩, ⟨_, mem_buy hs, by simp [tri]⟩⟩
  exact group_hits hj coin s c ha

variable [Fintype V]

theorem localRed_budget (I : Type*) [DecidableEq I] [Fintype I]
    {u : V} (hu : u ≠ a) (S : Finset J) (l m : J → V) (hs : 2 ≤ S.card)
    (hl : ∀ j ∈ S, l j ≠ a ∧ l j ≠ u) (hm : ∀ j ∈ S, m j ≠ a ∧ m j ≠ u) :
    bill (localRed I a u S l m) ≤ 28 * S.card := by
  unfold localRed
  split
  · rename_i hh
    rw [bill_buy, charge_always]
    change 116 * mass (spin a u true) ≤ _
    rw [spin_mean hu]
    linarith only [show (3 : ℚ) ≤ S.card by exact_mod_cast hh]
  exact group_budget I hu S l m hs hl hm

end
end Tuza.Requests
