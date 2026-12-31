import Tuza.Direct20WireBudget

/-! ## Sections 19–20. The exceptional contacts are selected after the inbox is fixed

Exactly the sole large-C recipients with discounted D′ endpoints are
withdrawn. Every other call admits its ordinary transfer at the price
determined by the inbox. -/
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

namespace Wire
variable (W : Wire X) {a : C.scarceSites}

open Draft19
variable {J : Type*} [Fintype J] {B : Draft19.Batch C J}
    {E : Finset (Edges V)} {N : ∀ i : E, C.TicketSite i.val}
    {Z : B.Setup h N} {F₀ : Finset J}
include h

theorem sole_call (he : W.neighbor h T = .priorityC false) :
    ∃ (z : Call X T) (ha : X.entry z.j ∈ C.scarceSites),
      W.Y.rate ⟨_,ha⟩ = .C4 ∧ (W.reds ⟨_,ha⟩).card < 2 := by
  by_cases ht : Nonempty (Call X T)
  case neg => simp [neighbor,ht] at he
  obtain ⟨z⟩ := ht
  rcases mem_union.mp z.main with hy|hs
  · rw [W.price_fan h z hy] at he
    split at he <;> contradiction
  rcases mem_union.mp hs with ha|hk
  · let a : C.scarceSites := ⟨_,ha⟩
    rw [W.price_scarce h z (a := a) rfl] at he
    split at he
    case isFalse => contradiction
    refine ⟨z,ha,?_⟩
    change W.Y.rate a = .C4 ∧ (W.reds a).card < 2
    cases hr : W.Y.rate a <;> simp [hr,ScarceRate.shortNeighbor] at he ⊢
    exact he
  rw [W.price_K h z hk] at he
  split at he <;> contradiction

theorem sole_receipt {j : J} (hs : ∃ i ∈ late X, X.entry i = B.single j)
    (ht : Nonempty (Call X (B.request j)) → B.request j ∈ W.U)
    (he : W.neighbor h (B.request j) = .priorityC false) :
    ∃ q : C.Short19Request, q.source = B.single j ∧ q.contact = B.request j ∧
      W.Y.rate q.dest = .C4 ∧ W.reds q.dest = {q.red} := by
  obtain ⟨z,ha,hr,hc⟩ := W.sole_call h he
  obtain ⟨i,hi',hi⟩ := hs
  have hm : ¬Disjoint (B.request j) (X.entry i) := by
    rw [hi]
    exact not_disjoint_iff.mpr ⟨_,B.contains j,(B.row j).second⟩
  obtain rfl := z.source_unique h (mem_sdiff.mp hi').2 hm
  have hk : z.r ∈ W.reds ⟨_,ha⟩ :=
    W.marked h z (ht ⟨z⟩) rfl (.inl (by rw [hr]; decide))
  have hh : (W.reds ⟨_,ha⟩).card = 1 := by
    have := card_pos.mpr (show (W.reds ⟨_,ha⟩).Nonempty from ⟨_,hk⟩)
    omega
  obtain ⟨r,he'⟩ := card_eq_one.mp hh
  rw [he',mem_singleton] at hk
  exact ⟨z.request ha,hi,z.eq.symm,hr,by rw [←hk] at he'; exact he'⟩

theorem no_individual {n : ℕ} {hn : n ≤ 48} : W.neighbor h T ≠ .individual n hn := by
  rcases W.kind h T with he|he|he|⟨a,he⟩ <;> rw [he] <;> try (intro hh; contradiction)
  cases W.Y.rate a <;> simp [ScarceRate.shortNeighbor]

theorem ordinary {j : J} (he : Z.tariff j = 43/4 → W.neighbor h T ≠ .priorityC false) :
    Z.ordinary19 j (W.neighbor h T) := by
  intro hp
  refine ⟨he hp,?_⟩
  rintro _ _ _ (hs|⟨n,hn,ht,_⟩)
  · exact (he hp hs).elim
  exact (W.no_individual h ht).elim

/-- Apply this to the unmatched D′ requests. The list can include other
destinations. Only calls to the priority family can enter the exception. -/
theorem select19 (Z : B.Setup h N) (F₀ : Finset J) (hd : F₀ ⊆ B.singlesLeft)
    (hs : ∀ j ∈ F₀, ∃ i ∈ late X, X.entry i = B.single j)
    (ht : ∀ j ∈ F₀, Nonempty (Call X (B.request j)) → B.request j ∈ W.U) :
    ∃ A : Z.Affected W.Y W.reds, A.senders ⊆ F₀ ∧
      (∀ j ∈ A.senders, W.neighbor h (B.request j) = .priorityC false ∧ B.request j ∈ W.U) ∧
      ∀ j ∈ F₀ \ A.senders, Z.ordinary19 j (W.neighbor h (B.request j)) := by
  let I := F₀.filter fun j => W.neighbor h (B.request j) = .priorityC false
  have hI : I ⊆ F₀ := filter_subset _ _
  choose q hq hq' hc he using (fun i : I =>
    W.sole_receipt h (hs i (hI i.property)) (ht i (hI i.property)) (mem_filter.mp i.property).2)
  obtain ⟨A,ha,hp⟩ := Z.select W.Y W.reds I (hI.trans hd) q hq hq'
    (fun i => by rw [he]; simp)
  refine ⟨A,ha.trans hI,?_,?_⟩
  · intro j hj
    have hh := (mem_filter.mp (ha hj)).2
    obtain ⟨z,_⟩ := W.sole_call h hh
    exact ⟨hh,ht j (hI (ha hj)) ⟨z⟩⟩
  intro j hj
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
  apply W.ordinary h
  intro hz hh
  let i : I := ⟨j,mem_filter.mpr ⟨hj,hh⟩⟩
  have hu := hp i hn
  rw [hc,he,card_singleton,show Z.tariff i = 43/4 from hz] at hu
  norm_num [ScarceRate.shortPrice,ScarceRate.shortNeighbor,routine] at hu

end Wire
end
end Tuza.ColorPlan.RegularIndex.Draft14.Direct20
