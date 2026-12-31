import Tuza.Direct20Finish
import Tuza.Direct15Join

/-! # §§18–22. Substitutions with additional P designations
The reserve, switched payments and regular permissions are pooled with
the same costs as in the original accounts. -/
namespace Tuza.ColorPlan.RegularIndex.Direct15.Pair
open Draft14 Draft14.Direct20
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

open Draft19
section Joint
variable {h} {D : Direct20.Policy X} (R : Direct20.Book D h K P)
    {A : Finset C.scarceSites} {a t : C.scarceSites} {π : Order V}
    {J : Type*} [Fintype J] {B : Draft19.Batch C J}
    {E H : Finset (Edges V)} {N : ∀ i : E, C.TicketSite i.val}
    {U : C.MarkBuy}

open Batch.Setup
variable {Z : B.Setup h N} (A₀ : Z.Affected D.Y D.Q)
    (V₀ : J → Tuza.Requests.Neighbor)
    {GZ : Finset (Edges V)} {red : Edges V → Sym2 V}
    (L : ∀ i : GZ, Front C i.val (red i.val)) (M M' : GZ → Tuza.Requests.Neighbor)
    {n m p₀ : ℝ} {d d' : ℕ}


set_option maxHeartbeats 1800000 in
theorem finish19 (E₀ : Finset (Fin (singleCount F))) (hs : R.Stores N)
    (ha : A₀.senders ⊆ B.unmatched L) (hr : Set.InjOn red ↑GZ)
    (hp : ∀ j ∈ A₀.left L, SinglePartner F (B.single j) (B.request j))
    (hc : ∀ j ∈ A₀.left L, Z.ordinary19 j (V₀ j))
    (ho : ∀ j, B.single j ∉ E)
    (ht : ∀ (i : GZ) T b c, (L i).ticket.Due T b c → ∃ j, (N j).Due T b c)
    {long : Fin (singleCount F) → Edges V → Prop} {v : JointDraw V → Supply F}
    {x y : JointDraw V → Coin V → C.MarkTally} {Y Z' : JointDraw V → Coin V → C.MarkBuy}
    {O : JointDraw V → Coin V → X.Orders}
    (hv : MeanSupply X (early X) v)
    (hh : ∀ w s, Direct20.Book.OtherHeads (K := K) (D := D) Z hi (Y w s))
    (hl : ∀ w s i j, ((N i).request j).role = .both → ((N i).request j).local18 (Y w s))
    (hx : ∀ w s, C.MarkBound (Y w s) (x w s) d n)
    (hy : ∀ w s, C.MarkBound (Z' w s) (y w s) d' m)
    (hn : n + C.scarceSites.card + 4 * Fintype.card J + C.release.card + Z.assembly.terms +
        2 * GZ.card + m ≤ p₀ * packingNumber G)
    (hb : (𝔼 w, 𝔼 s, (C.tallyWeight (x w s) + C.tallyWeight (y w s) + X.totalOrders P (O w s))) +
        D.openPrice (D.exempt A₀) + ((∑ i, (N i).fee : ℚ) : ℝ) - R.fees -
          ((∑ i, (L i).ticket.fee : ℚ) : ℝ) + 86 * (Fintype.card J + (GZ.card : ℝ)) ≤
        86 * (late X).card + (forwards (A₀.left L) V₀ : ℝ) + Draft19.outgoing L B.requests M M')
    (hd : ∀ w s b σ c, ∀ j ∈ late X, ∀ T e k, C.Incidence (X.entry j) T e k →
        owed E₀ D P v long w s j T b → ¬K.secured b σ c T → Disjoint T (Z' w s b σ c) →
        A₀.missing19 V₀ L M M' hi (Y w s) b σ c s T →
        X.ToRegular j T ∧ X.fulfills j T (O w s) b) :
    remaining E₀ R (D.exempt A₀) long (max (max d 21) d') p₀ := by
  choose W u hw hu hc' hg using fun w =>
    R.switch19 hi A₀ V₀ L M M' hs ha hr hp hc ho ht w (hh w) (hl w) (hx w)
  refine ⟨v,hv,O,fun w s => Direct20.Book.join (W w s) (Z' w s),
    fun w s b σ c => u w s b σ c + y w s b σ c,?_,?_,?_,?_⟩
  · intro w s b σ c T hm hW
    exact hc' w s b σ c T hm (hW.mono_right subset_union_left)
  · intro w s b σ c j hj T e k I hq hm hW
    exact hd w s b σ c j hj T e k I hq hm (hW.mono_right subset_union_right)
      (hg w s b σ c K T hm (hW.mono_right subset_union_left))
  · exact fun w s => ((hw w s).union (hy w s)).relax le_rfl hn
  have he := expect_le_expect (s := univ) fun w _ => hu w
  simp only [expect_add_distrib,expect_sub_distrib,Fintype.expect_const] at he
  rw [mean_first (fun π => C.tallyWeight (R.tally (D.exempt A₀) π))] at he
  simp only [C.tally_add,expect_add_distrib] at hb ⊢
  linarith only [he,hb]

end Joint
end
end Tuza.ColorPlan.RegularIndex.Direct15.Pair

