import Tuza.NormalCost
import Tuza.Results
import Tuza.FinalOmissions

/-!
# What remains after normalization

The first release, count of distinct closings, choice of optimum, and
deterministic six-edge argument do not need to be hypothesized. We retain
the freedom to release more ordinary bases in the local analysis.
-/

namespace Tuza
open Finset Sym2 Components
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {O B : GroupFamily (Sym2 V)}

structure Sources (G : SimpleGraph V) (O : GroupFamily (Sym2 V)) where
  source : Sym2 V → PageGroup (Sym2 V)
  inj : Set.InjOn source ↑(supplement G O)
  closing : ∀ e ∈ supplement G O, source e ∈ books O ∧ e ∈ closings G (source e)
  count : (bases ((supplement G O).image source)).card = (supplement G O).card

def Sources.released (S : Sources G O) := bases ((supplement G O).image S.source)

theorem Sources.sub (S : Sources G O) : S.released ⊆ bases O := by
  intro e he
  obtain ⟨g,hg,he⟩ := mem_biUnion.mp he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_filter.mp hg).1
  exact mem_biUnion.mpr ⟨_,(S.closing i hi).1,he⟩

theorem NormalBlocks.sources (N : NormalBlocks G O B) : Nonempty (Sources G O) := by
  obtain ⟨f,hi,ha,hc⟩ := N.input_sources
  exact ⟨f,hi,ha,hc⟩

theorem NormalBlocks.count_extended (N : NormalBlocks G O B) (S : Sources G O)
    {J : Finset (Sym2 V)} (hj : S.released ⊆ J) :
    (supplement G (B ∪ O)).card ≤ J.card + (inputless G O B).card := by
  have h : (supplement G O).card ≤ J.card := S.count ▸ card_le_card hj
  exact N.supplement_bound.trans (Nat.add_le_add_right h _)

/-- Joint local obligations of §§4–21 for one selection of source books.
The cover and charge checks in the policies must hold simultaneously. -/
structure Funding (B : GroupFamily (Sym2 V)) (S : Sources G O) where
  J : Finset (Sym2 V)
  contains : S.released ⊆ J
  ordinary : J ⊆ bases O
  repairs : Repairs G (B ∪ O)
  ledger : Ledger (singleCount (B ∪ O)) J.card
  savings : (∑ s, ledger.saving s) ≤ (repairs.omitEdges.card : ℝ) - repairs.buy.card
  aux : ℕ
  head : Policy G (B ∪ O) B J aux
  tail : Policy G (B ∪ O) B J aux
  charges : Charges head tail ledger (inputless G O B).card

variable {S : Sources G O}

def Funding.program (M : Funding B S) (N : NormalBlocks G O B) (hn : Nonempty V) :
    Program G (B ∪ O) where
  optimal := N.optimal
  blocks := B
  blocks_sub := N.blocks_sub
  extra := (N.extra hn).choose
  closing := (N.extra hn).choose_spec
  initial := N.initial
  released := M.J
  released_sub := by rw [N.ordinary_eq]; exact M.ordinary
  k := (inputless G O B).card
  count := N.count_extended S M.contains
  repairs := M.repairs
  ledger := M.ledger
  savings := M.savings
  aux := M.aux
  head := M.head
  tail := M.tail
  charges := M.charges

/-- The requested inequality with the full deterministic deficit.
All selection and numerical conditions up to the local funding step
are supplied by the preceding graph lemmas. -/
theorem funding_reduction (G : SimpleGraph V)
    (make : ∀ O B, NormalBlocks G O B → ∀ S : Sources G O, Nonempty (Funding B S)) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  obtain ⟨F,h⟩ := exists_optimal (triangles G)
  by_cases ht : (triangles G).Nonempty
  · obtain ⟨t,ht⟩ := ht
    obtain ⟨v,_⟩ := (mem_triangles G).mp ht
    obtain ⟨O,B,N,_⟩ := h.normalized ⟨v⟩
    obtain ⟨S⟩ := N.sources
    obtain ⟨M⟩ := make O B N S
    rw [deficit_eq N.optimal]
    exact (M.program N ⟨v⟩).full_deficit
  · have h0 : IsCover (triangles G) ∅ := fun t h => False.elim (ht ⟨t,h⟩)
    have hc : coveringNumber G ≤ 0 := h0.tau_le
    rw [deficit_eq h]
    unfold packingNumber
    omega

end
end Tuza
