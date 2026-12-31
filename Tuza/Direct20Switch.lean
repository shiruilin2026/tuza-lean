import Tuza.Direct20Affected

/-! ## Sections 18–20. Common ticket sheet on the priority and contact draws

Insert the paid priority sites into the sheet before making the simultaneous
substitutions. The left and right purchases below are the additional
purchases made before and after the substitutions. Only the first is
needed for the local tests on withdrawn heads. -/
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

open Draft19
namespace Book
variable {h} {D : Policy X} (R : Book D h K P)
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


def join (U W : C.MarkBuy) : C.MarkBuy := fun b σ c => U b σ c ∪ W b σ c

theorem other_mono {W : C.MarkBuy}
    (hu : ∀ σ c, U true σ c ⊆ W true σ c)
    (hl : OtherHeads (K := K) (D := D) Z hi U) : OtherHeads (K := K) (D := D) Z hi W := by
  intro j hj l hl' a p r hr H hn σ c he
  exact (hl j hj l hl' a p r hr H hn σ c he).imp_left
    fun h₀ => Z.handled_mono hi h₀ (hu σ c)

theorem after (hs : R.Stores N) (hu : R.buy (D.exempt A₀) w.1 b σ c ⊆ U b σ c)
    (hm : A₀.missing19 V₀ L M M' hi U b σ c s T) :
    Disjoint T (R.buy (D.exempt A₀) w.1 b σ c) ∧
      (∀ a, ¬ (R.tickets a).Due T b c) ∧ D.exceptions (D.exempt A₀) b T := by
  refine ⟨by_contra fun hg => hm.1 (R.safe hi Z hs hu hg),?_,D.receipts A₀ hm.2.2.2.2⟩
  intro a
  obtain ⟨ha,he⟩ := hs a
  rw [←he]
  exact hm.2.1 _

set_option maxHeartbeats 1800000 in
theorem switch19 (hs : R.Stores N)
    (ha : A₀.senders ⊆ B.unmatched L) (hr : Set.InjOn red ↑GZ)
    (hp : ∀ j ∈ A₀.left L, SinglePartner F (B.single j) (B.request j))
    (hc : ∀ j ∈ A₀.left L, Z.ordinary19 j (V₀ j))
    (ho : ∀ j, B.single j ∉ E)
    (ht : ∀ (i : GZ) T b c, (L i).ticket.Due T b c → ∃ j, (N j).Due T b c)
    (w : JointDraw V) {x : Coin V → C.MarkTally} {Y : Coin V → C.MarkBuy}
    (hh : ∀ s, OtherHeads (K := K) (D := D) Z hi (Y s))
    (hl : ∀ s i j, ((N i).request j).role = .both → ((N i).request j).local18 (Y s))
    (hx : ∀ s, C.MarkBound (Y s) (x s) d n) :
    ∃ (W : Coin V → C.MarkBuy) (u : Coin V → C.MarkTally),
      (∀ s, C.MarkBound (W s) (u s) (max d 21)
        (n + C.scarceSites.card + 4 * Fintype.card J + C.release.card + Z.assembly.terms + 2 * GZ.card)) ∧
      (𝔼 s, C.tallyWeight (u s)) + (forwards (A₀.left L) V₀ : ℝ) + outgoing L B.requests M M' ≤
        (𝔼 s, C.tallyWeight (x s)) + C.tallyWeight (R.tally (D.exempt A₀) w.1) +
        14 * C.release.card + 86 * (Fintype.card J + ((D.exempt A₀).card : ℝ) + GZ.card) +
        ((∑ i, (N i).fee : ℚ) : ℝ) - ((∑ i, (L i).ticket.fee : ℚ) : ℝ) ∧
      (∀ s, R.received (D.exempt A₀) w (W s)) ∧
      ∀ s b σ c (K' : C.BlockKit) T, ¬K'.secured b σ c T → Disjoint T (W s b σ c) →
        A₀.missing19 V₀ L M M' hi (Y s) b σ c s T := by
  let U (s) := join (Y s) (R.buy (D.exempt A₀) w.1)
  have hh' (s) : Z.lightHeads X K hi D.Y D.Q (U s) :=
    R.lightHeads hi Z hs (D.approved A₀) (fun _ _ => subset_union_right)
      (other_mono hi (fun _ _ => subset_union_left) (hh s))
  have hl' (s i j) (hj : ((N i).request j).role = .both) : ((N i).request j).local18 (U s) := by
    rcases hl s i j hj with h₁|h₂|⟨u,hu,hw⟩
    · exact .inl h₁
    · exact .inr (.inl (fun σ c he hn => mem_union_left _ (h₂ σ c he hn)))
    exact .inr (.inr ⟨u,hu,fun σ c => (hw σ c).trans subset_union_left⟩)
  obtain ⟨W,u,hw,hu,hm⟩ := A₀.all19 V₀ L M M' ha hr hp hc ho ht hh' hl'
    (fun s => (hx s).union (R.bound (D.exempt A₀) w.1))
  refine ⟨W,u,fun s => (hw s).relax (by omega) le_rfl,?_,?_,?_⟩
  · simp only [C.tally_add,expect_add_distrib,Fintype.expect_const] at hu
    rw [D.exempt_count]
    exact hu
  · intro s b σ c T hn hg
    exact R.after hi A₀ V₀ L M M' hs subset_union_right (hm s b σ c K T hn hg)
  intro s b σ c K' T hn hg
  have hd := hm s b σ c K' T hn hg
  exact ⟨fun hf => hd.1 (Z.handled_mono hi hf subset_union_left),hd.2⟩

end Book
end
end Tuza.ColorPlan.RegularIndex.Draft14.Direct20
