import Tuza.Direct19Base

/-! ## §§18–19. Joint purchases on the same draw for every remaining case -/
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



variable {Z : Finset (Edges V)} {red : Edges V → Sym2 V}
    (L : ∀ i : Z, Front C i.val (red i.val)) (M M' : Z → Tuza.Requests.Neighbor)

def left := B.unmatched L \ A.senders

theorem split (ha : A.senders ⊆ B.unmatched L) (hr : Set.InjOn red ↑Z) :
    ((∑ T ∈ B.requests, dueFrom L B.requests T : ℚ) : ℝ) +
      ((∑ j ∈ A.left L, R.tariff j : ℚ) : ℝ) ≤
      ((∑ j ∈ B.singlesLeft \ A.senders, R.tariff j : ℚ) : ℝ) := by
  have hh := R.cancel L hr
  have hu := sum_sdiff (f := R.tariff) ha
  have hv := sum_sdiff (f := R.tariff) A.unpaired
  rw [←Rat.cast_add]
  apply Rat.cast_le.mpr
  unfold left
  linarith only [hh,hu,hv]

def missing19 (hi : C.DistinctInputs) (U : C.MarkBuy) (b : Bool)
    (σ : C.B → Fin 3) (c : V → Bool) (s : Picks V) (T : Edges V) : Prop :=
  ¬ R.handled hi U b σ c T ∧ (∀ i, ¬(P i).Due T b c) ∧
  (∀ (i : Z) p q, C.Incidence i.val T p q → open19 L B.requests M M' i b s T) ∧
  (∀ j p q, C.Incidence (B.single j) T p q →
    j ∈ A.left L ∧ T = B.request j ∧ ¬take19 (N j) T b s) ∧
  ∀ i p q, C.Incidence (A.receipt i).dest.val T p q →
    b = true ∧ p = Y.first (A.receipt i).dest ∧ C.BasicKey p q ∧ q ∉ Q (A.receipt i).dest

set_option maxHeartbeats 1800000 in
theorem all19 (ha : A.senders ⊆ B.unmatched L) (hr : Set.InjOn red ↑Z)
    (hp : ∀ j ∈ A.left L, SinglePartner F (B.single j) (B.request j))
    (hc : ∀ j ∈ A.left L, R.ordinary19 j (N j))
    (ho : ∀ j, B.single j ∉ E)
    (ht : ∀ (i : Z) T b c, (L i).ticket.Due T b c → ∃ j, (P j).Due T b c)
    {x : Picks V → C.MarkTally} {U : Picks V → C.MarkBuy} {d : ℕ} {n : ℝ}
    (hh : ∀ s, R.lightHeads X K hi Y Q (U s))
    (hs : ∀ s i j, ((P i).request j).role = .both → ((P i).request j).local18 (U s))
    (hx : ∀ s, C.MarkBound (U s) (x s) d n) :
    ∃ (W : Picks V → C.MarkBuy) (u : Picks V → C.MarkTally),
      (∀ s, C.MarkBound (W s) (u s) (max d 21)
        (n + 4 * Fintype.card J + C.release.card + R.assembly.terms + 2 * Z.card)) ∧
      (𝔼 s, C.tallyWeight (u s)) + (forwards (A.left L) N : ℝ) + outgoing L B.requests M M' ≤
        (𝔼 s, C.tallyWeight (x s)) + 14 * C.release.card +
        86 * (Fintype.card J + (A.senders.card : ℝ) + Z.card) +
        ((∑ i, (P i).fee : ℚ) : ℝ) - ((∑ i, (L i).ticket.fee : ℚ) : ℝ) ∧
      ∀ s b σ c (K : C.BlockKit) T, ¬K.secured b σ c T → Disjoint T (W s b σ c) →
        A.missing19 N L M M' hi (U s) b σ c s T := by
  have hd : A.left L ⊆ B.singlesLeft := sdiff_subset.trans (filter_subset _ _)
  have ht' : Disjoint A.senders (A.left L) := disjoint_left.mpr fun _ h₁ h₂ =>
    (mem_sdiff.mp h₂).2 h₁
  choose W u hw hu hw' using fun s => A.base (A.left L) hd ht' ho (hh s) (hs s) (hx s)
  obtain ⟨W₁,u₁,h₁,hp₁,hw₁⟩ := R.deliveries (A.left L) N hd hp hc
  obtain ⟨W₂,u₂,h₂,hp₂,hw₂⟩ := contact_pool L B.requests M M' h
  refine ⟨fun s b σ c => (W s b σ c ∪ W₁ s b σ c) ∪ W₂ s b σ c,
    fun s b σ c => (u s b σ c + u₁ s b σ c) + u₂ s b σ c,?_,?_,?_⟩
  · intro s
    refine (((hw s).union (h₁ s)).union (h₂ s)).relax (by omega) ?_
    linarith only [Nat.cast_le (α := ℝ) |>.mpr (card_le_univ (A.left L))]
  · have he := expect_le_expect (s := univ) (fun s _ => hu s)
    simp only [expect_add_distrib,Fintype.expect_const] at he
    simp only [C.tally_add,expect_add_distrib]
    linarith only [he,hp₁,hp₂,A.split L ha hr]
  intro s b σ c K T hn hg
  obtain ⟨hg',hg₂⟩ := disjoint_union_right.mp hg
  obtain ⟨hg₀,hg₁⟩ := disjoint_union_right.mp hg'
  rcases hw' s b σ c K T hn hg₀ with ⟨hm,hq,hj,hc'⟩|⟨j,hj,k,rfl,he,hk⟩
  · refine ⟨hm,hq,?_,?_,hc'⟩
    · intro i p q I
      refine ((hw₂ s K b σ c T hn hg₂ i).2 p q I).resolve_left ?_
      intro hh
      obtain ⟨j,hj'⟩ := ht i T b c hh
      exact hq j hj'
    intro j p q I
    obtain ⟨hj',rfl⟩ := hj j p q I
    obtain ⟨hl,hs'⟩ := mem_sdiff.mp hj'
    have ha' : j ∈ A.left L := by
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hl,?_⟩,hs'⟩
      rintro ⟨i,hh⟩
      exact (hw₂ s K b σ c _ hn hg₂ i).1 hh (mem_image_of_mem B.request hl)
    exact ⟨ha',rfl,fun hh => (hw₁ s b σ c K j ha').1 hh hn hg₁⟩
  exact ((hw₁ s b σ c K j hj).2 k he hk hn hg₁).elim

end Affected
end Setup
end
end Tuza.ColorPlan.Draft19.Batch
