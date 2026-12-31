import Tuza.Direct19Deliveries
namespace Tuza.ColorPlan.Draft19.Batch
open Finset Sym2 FullCut RegularIndex
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {B : Batch C J} {h : IsOptimal (triangles G) F}
    {E : Finset (Edges V)} {P : ∀ i : E, C.TicketSite i.val}
    {T S : Edges V} {p q r : Sym2 V}
namespace Setup
variable {R : B.Setup h P} {X : C.RegularIndex} {K : C.BlockKit}
    {hi : C.DistinctInputs} {Y : C.ScarceTable}
    {Q : C.scarceSites → Finset (Sym2 V)} {U : C.MarkBuy}


open Tickets Tuza.Requests
namespace Affected
variable (A : R.Affected Y Q) (D : Finset J) (N : J → Tuza.Requests.Neighbor)


def combined (hd : D ⊆ B.singlesLeft) : R.Withheld where
  senders := A.senders ∪ R.discounts D
  unpaired := union_subset A.unpaired ((filter_subset _ _).trans hd)
  price := fun i => (mem_union.mp i.property).elim (fun hh => A.price ⟨i.val,hh⟩)
    (fun hh => (mem_filter.mp hh).2)

def residual (b : Bool) (σ : C.B → Fin 3) (c : V → Bool) (T : Edges V)
    (hi : C.DistinctInputs) (U : C.MarkBuy) :=
  ¬R.handled hi U b σ c T ∧
    (∀ i, ¬ (P i).Due T b c) ∧
    (∀ j p q, C.Incidence (B.single j) T p q →
      j ∈ B.singlesLeft \ A.senders ∧ T = B.request j) ∧
    ∀ i p q, C.Incidence (A.receipt i).dest.val T p q →
      b = true ∧ p = Y.first (A.receipt i).dest ∧ C.BasicKey p q ∧ q ∉ Q (A.receipt i).dest

set_option maxHeartbeats 1400000 in
theorem base (hd : D ⊆ B.singlesLeft) (ha : Disjoint A.senders D) {x : C.MarkTally} {d : ℕ} {n : ℝ} (ho : ∀ j, B.single j ∉ E)
    (hh : R.lightHeads X K hi Y Q U)
    (hs : ∀ i j, ((P i).request j).role = .both → ((P i).request j).local18 U)
    (hx : C.MarkBound U x d n) :
    ∃ (W : C.MarkBuy) (u : C.MarkTally),
      C.MarkBound W u (max d 21)
        (n + 3 * Fintype.card J + C.release.card + R.assembly.terms) ∧
      C.tallyWeight u + ((∑ j ∈ B.singlesLeft \ A.senders, R.tariff j : ℚ) : ℝ) +
        38 * (R.discounts D).card ≤
        C.tallyWeight x + 14 * C.release.card + 86 * (Fintype.card J + (A.senders.card : ℝ)) +
          ((∑ i, (P i).fee : ℚ) : ℝ) ∧
      ∀ b σ c (K : C.BlockKit) T, ¬ K.secured b σ c T → Disjoint T (W b σ c) →
        A.residual b σ c T hi U ∨
          ∃ j ∈ D, ∃ k, T = (R.A.row k).contact ∧ R.replaced j k ∧ (R.A.row k).required b c := by
  let H := A.combined D hd
  obtain ⟨W,u,hw,hu,hb⟩ := H.open_sheet hi ho hs hx
  obtain ⟨V₀,v,hV,hv,hp⟩ := A.swapped ho hh (hb.kept true)
  refine ⟨fun b σ c => W b σ c ∪ V₀ b σ c,_,(hw.union hV).relax (by omega) ?_,?_,?_⟩
  · linarith only [Nat.cast_le (α := ℝ) |>.mpr (card_le_univ A.senders)]
  · have he : H.senders.card = A.senders.card + (R.discounts D).card :=
      card_union_of_disjoint (ha.mono_right (filter_subset _ _))
    rw [he,Nat.cast_add] at hu
    rw [C.tally_add]
    linarith only [hu,hv,A.deducted,Nat.cast_nonneg (α := ℝ) A.coincident.card,
      Nat.cast_nonneg (α := ℝ) A.senders.card]
  intro b σ c K T hn hg
  rcases hb.missed b σ c K T hn (hg.mono_right subset_union_left) with
      ⟨i,k,rfl,he,hr⟩|⟨hm,hq,hj⟩
  · rcases mem_union.mp i.property with hi|hi
    · exact ((A.service hp ⟨i.val,hi⟩ K b σ c).1 k he hr hn hg).elim
    exact .inr ⟨i.val,(mem_filter.mp hi).1,k,rfl,⟨H.price i,H.outer i,he⟩,hr⟩
  refine .inl ⟨hm,hq,?_,fun i p q I => (A.service hp i K b σ c).2.2.2 T p q I hn hg⟩
  intro j p q I
  obtain ⟨hj',he⟩ := hj j p q I
  refine ⟨mem_sdiff.mpr ⟨hj',?_⟩,he⟩
  intro ht
  subst T
  exact (A.service hp ⟨j,ht⟩ K b σ c).2.1 hn hg

end Affected
end Setup
end
end Tuza.ColorPlan.Draft19.Batch
