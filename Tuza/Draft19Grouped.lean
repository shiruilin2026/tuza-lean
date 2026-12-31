import Tuza.Draft19Joint

/-! ## Preliminary grouping before issuing any short requests (§§19, 21, 22)

The partition, long accounts and G/Z tickets are selected before the
opposite ends' tariffs or any draws. Even the repeated groups and D′
users share the original register, so no new release budget is added. -/
namespace Tuza.ColorPlan.Draft19
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f g k r : Sym2 V}
variable {J H : Type*} [Fintype J] [Fintype H]
    {E : Finset (Edges V)} {red : Edges V → Sym2 V}
    (h : IsOptimal (triangles G) F)
    (P : ∀ i : E, C.TicketSite i.val)
    (W : C.TicketSheet H)
    (B : C.PrimeBatch J)

include h
set_option maxHeartbeats 1200000 in
theorem grouped (hi : C.DistinctInputs) (GZ : Finset (Edges V)) (L R : Edges V → Sym2 V)
    (Hgz : ∀ S ∈ GZ, C.LatePair S (L S) (R S))
    {X : C.MarkBuy} {d : ℕ} {n : ℝ} {x : C.MarkTally}
    (ho : ∀ j, ∀ S ∈ GZ, (W.row j).demand ∉ S)
    (he : ∀ j, B.single j ∉ GZ) (hd : ∀ i j, B.contact i ≠ (W.row j).contact)
    (hn : ∀ j, (W.row j).role ≠ .prime) (hs : W.Separate)
    (hx : W.ready W.plain X) (hl : C.MarkBound X x d n) :
    ∃ (U : Finset (Edges V)) (A : ∀ i : U, Front C i.val (R i.val)),
      U ⊆ GZ ∧ Set.InjOn R ↑U ∧
      (∀ S ∈ U, ∀ T ∈ GZ, ∀ f g k, C.PriorityJoin S T f g k → f ≠ L S → g = L T) ∧
      ∀ (D : Finset (Edges V)) (N M : U → Tuza.Requests.Neighbor),
      ∃ (Y : Draw19 U → C.MarkBuy) (u : Draw19 U → C.MarkTally) (tariff : J → ℚ),
      (∀ s, C.MarkBound (Y s) (u s) (max d 21)
        (n + C.release.card + 3 * B.pairs.card + Fintype.card J + 2 * GZ.card)) ∧
      (∀ j, tariff j = 43/4 ∨ tariff j = 12) ∧
      (𝔼 s, C.tallyWeight (u s)) + outgoing A (requests B D) N M +
        ((∑ j ∈ unmatched B A, tariff j : ℚ) : ℝ) ≤
        C.tallyWeight x + 14 * C.release.card + 86 * (Fintype.card J + (GZ.card : ℝ)) +
        ((∑ j, (W.row j).role.rate : ℚ) : ℝ) + ((∑ T ∈ D, dueFrom A (requests B D) T : ℚ) : ℝ) ∧
      ∀ s b σ c,
      (∀ T, W.safe W.plain X b σ c T → ¬Disjoint T (Y s b σ c)) ∧
      (∀ j, (W.row j).required b c → ¬Disjoint (W.row j).contact (Y s b σ c)) ∧
      ∀ (K : C.BlockKit) T, ¬K.secured b σ c T → Disjoint T (Y s b σ c) →
        (∀ i : U, (A i).requested T → T ∉ D) ∧
        (∀ S ∈ GZ, ∀ p q, C.Incidence S T p q →
          ∃ i : U, i.val = S ∧ uncovered A (requests B D) N M i b s T) ∧
        ∀ j p q, C.Incidence (B.single j) T p q → j ∈ unmatched B A ∧ T = B.request j := by
  obtain ⟨Q,U,hu,huq,HQ,hr,ht⟩ := LatePair.split h hi L R Hgz
  have subU : U ⊆ GZ := hu.symm ▸ (subset_union_right : U ⊆ Q ∪ U)
  have subQ : Q ⊆ GZ := hu.symm ▸ (subset_union_left : Q ⊆ Q ∪ U)
  have size : (GZ.card : ℝ) = Q.card + (U.card : ℝ) := by rw [hu,card_union_of_disjoint huq,Nat.cast_add]
  let A (i : U) := Classical.choice (fronts h hi (Hgz _ (subU i.property)))
  refine ⟨U,A,subU,hr,ht,?_⟩
  intro D N M
  obtain ⟨P,Y₀,u₀,hP,hY₀,hu₀,hc⟩ := HQ
  have hp : Late P := fun i j => (hP i j).1
  have hf : Fresh P W := fun j i => ho j _ (subQ i.property)
  let W' := attach h P W hf
  have hf' : Fresh (fun i => (A i).ticket) W' := by
    rintro (j|j) i
    · intro hv
      have heq := ((P j.1).request j.2).owner h.feasible (P j.1).single
        ((P j.1).demand j.2) (A i).ticket.single hv ((P j.1).request j.2).mem_demand
      exact disjoint_left.mp huq j.1.property (heq.symm ▸ i.property)
    exact ho j _ (subU i.property)
  have hfee : (∑ j, (W'.row j).role.rate : ℚ) =
      (∑ i, (P i).fee : ℚ) + ∑ j, (W.row j).role.rate := by
    rw [Fintype.sum_sum_type]
    simp only [W',attach,Sum.elim_inl,Sum.elim_inr,TicketSite.charge,TicketSite.fee]
  obtain ⟨Y,u,p,hY,hp',hu',hq⟩ := joint h W' B A D N M hr hf'
    (fun j hj => he j (subU hj)) (no_collision h P W B hf (fun j hj => he j (subQ hj)) hd)
    (no_prime h P W hf hp hn) (separated h P W hf hp hs) (ready h P W hf hp hx) hl
  refine ⟨fun s b σ c => Y s b σ c ∪ Y₀ b σ c,fun s b σ c => u s b σ c + u₀ b σ c,
    p,fun s => ((hY s).union hY₀).relax (by omega) ?_,hp',?_,?_⟩
  · linarith only [size,Nat.cast_nonneg (α := ℝ) Q.card]
  · rw [hfee,Rat.cast_add] at hu'
    simp only [C.tally_add,expect_add_distrib,Fintype.expect_const]
    linarith only [size,hu',hu₀]
  intro s b σ c
  obtain ⟨h₀,h₁,h₂⟩ := hq s b σ c
  refine ⟨fun T hT hd => h₀ T (safe h P W hf hp hT) (hd.mono_right subset_union_left),
    fun j hr hd => h₁ (.inr j) hr (hd.mono_right subset_union_left),?_⟩
  intro K T hn hd
  obtain ⟨hy,hy₀⟩ := disjoint_union_right.mp hd
  obtain ⟨hs,hU,hB⟩ := h₂ K T hn hy
  refine ⟨hs,?_,hB⟩
  intro S hS f k I
  rw [hu] at hS
  rcases mem_union.mp hS with hS|hS
  · obtain ⟨j,rfl,hj⟩ := hc K b σ c ⟨S,hS⟩ T f k I hn hy₀
    exact (h₁ (.inl ⟨⟨S,hS⟩,j⟩) hj hy).elim
  exact ⟨⟨S,hS⟩,rfl,hU ⟨S,hS⟩ f k I⟩

end
end Tuza.ColorPlan.Draft19
