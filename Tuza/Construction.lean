import Tuza.Ordinary
import Tuza.CutLocal
import Tuza.Comparison

/-!
# From local purchases to the weighted comparison

The open construction problem is separated into local statements. No
hypothesis below bounds the global cover number. Raw cut purchases are
generated from the graph and the choice of released bases. Each correction
deletes purchases and adds replacements. The per-contact bounds must still
be proved for the policies in §§4–21.
-/
namespace Tuza
open Finset Sym2
open scoped BigOperators
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F B : GroupFamily (Sym2 V)}

/-- The part of the deterministic construction that accounts for single
omissions. Each triangle exposed by an omission must be repaired. -/
structure Repairs (G : SimpleGraph V) (F : GroupFamily (Sym2 V)) where
  omitEdges : Finset (Sym2 V)
  buy : Finset (Sym2 V)
  sub : omitEdges ⊆ core F
  exposed : ∀ T ∈ triangles G, ¬ Disjoint T (core F) →
    Disjoint T (core F \ omitEdges) → Disjoint T (supplement G F) → ¬ Disjoint T buy

theorem Repairs.cover (R : Repairs G F) (h : IsOptimal (triangles G) F)
    (hb : B ⊆ books F) {extra : PageGroup (Sym2 V) → Sym2 V}
    (hex : ∀ g ∈ B, extra g ∈ closings G g ∧ extra g ∉ occupied F)
    (hd : ResidualDichotomy (triangles G) F (books F \ B)) :
    ∃ P : PaidCover (triangles G), P.bill ≤
      3 * (F.card : ℝ) - 2 * (books F).card + (supplement G F).card +
      6 * ((nu (triangles G) - F.card : ℕ) : ℝ) - (R.omitEdges.card - (R.buy.card : ℝ)) := by
  have h3 := triangles_triple G
  have ht : TripleSystem (residual (triangles G) F (books F \ B)) :=
    fun T hm => h3 _ (mem_residual.mp hm).1
  obtain ⟨C,hC,hc⟩ := ht.exists_cover
  have hsize := h.feasible.tau_residual_six h3 sdiff_subset hd
  let D := ((core F \ R.omitEdges) ∪ supplement G F) ∪ R.buy ∪ C
  have coverD : IsCover (triangles G) D := by
    intro T hT
    rw [← not_disjoint_iff]
    intro hmiss
    simp only [D,disjoint_union_right] at hmiss
    obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hmiss
    have hcore : Disjoint T (core F) :=
      by_contra fun hnc => R.exposed T hT hnc h₁ h₂ h₃
    have hdis := disjoint_union_right.mpr ⟨hcore,h₂⟩
    have ha : Avoidable F T := fun _ hi => h.feasible.avoiding hT hdis hi
    obtain ⟨e,he,he'⟩ := hC T (mem_residual.mpr
      ⟨hT,ha,h.missed_ordinary hb hex hT hdis⟩)
    exact disjoint_left.mp h₄ he he'
  have hh : D.card + 2 * (books F).card + R.omitEdges.card ≤
      3 * F.card + (supplement G F).card + 6 * (nu (triangles G) - F.card) + R.buy.card := by
    have hcore := h.feasible.card_core h3
    have hsub := card_sdiff_add_card_eq_card R.sub
    have hu := card_union_le (core F \ R.omitEdges) (supplement G F)
    have hv := card_union_le ((core F \ R.omitEdges) ∪ supplement G F) R.buy
    have hw := card_union_le (((core F \ R.omitEdges) ∪ supplement G F) ∪ R.buy) C
    unfold D
    omega
  refine ⟨⟨D,coverD,D.card,le_rfl⟩,?_⟩
  have hhr := (Nat.cast_le (α := ℝ)).mpr hh
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hhr
  dsimp
  linarith only [hhr]

/-- One outcome of one branch of the cut. The additional bill can be
negative. Dropping more edges than one adds creates a saving. -/
structure Changes (G : SimpleGraph V) (initial : Finset (Sym2 V)) where
  dropEdges : Finset (Sym2 V)
  addEdges : Finset (Sym2 V)
  sub : dropEdges ⊆ initial
  protect : ∀ T ∈ triangles G, Disjoint T (initial \ dropEdges) → ¬ Disjoint T addEdges
  net : ℝ
  estimate : (addEdges.card : ℝ) - dropEdges.card ≤ net

def Changes.result {initial : Finset (Sym2 V)} (C : Changes G initial) :
    PaidCover (triangles G) where
  edges := (initial \ C.dropEdges) ∪ C.addEdges
  covers := by
    intro T ht
    rw [← not_disjoint_iff,disjoint_union_right]
    exact fun hd => C.protect _ ht hd.1 hd.2
  bill := (initial.card : ℝ) + C.net
  pays := by
    have h := (Nat.cast_le (α := ℝ)).mpr (card_union_le (initial \ C.dropEdges) C.addEdges)
    have he := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card C.sub)
    rw [Nat.cast_add] at h he
    linarith only [h,he,C.estimate]


/-- A cut buys all compulsory bases and all noncrossing edges of the
extended support. Edges replaced by block rules are included in Changes. -/
def initialCut (G : SimpleGraph V) (F B : GroupFamily (Sym2 V)) (J : Finset (Sym2 V))
    (x : Signs.Cube (Fintype.card V)) : Finset (Sym2 V) :=
  Cut.purchase G (extended G F) (bases (F \ B) \ J) ∅ ∅ (Cut.color x)

theorem initial_mean {J : Finset (Sym2 V)} (hJ : J ⊆ bases (F \ B))
    (hc : (extended G F).card + (bases (F \ B)).card ≤ 3 * F.card + 3 * (books F).card) :
    2 * (𝔼 x, ((initialCut G F B J x).card : ℝ)) + J.card ≤
      6 * ((books F).card : ℝ) + 3 * singleCount F := by
  have hs : bases (F \ B) \ J ⊆ extended G F :=
    fun _ he => mem_union_left _ (in_old_support (bases_subset _ (mem_sdiff.mp he).1))
  have hm := Cut.cost_upper G (extended G F) (bases (F \ B) \ J) ∅ ∅
  simp only [sdiff_eq_empty_iff_subset.mpr hs,card_empty,Nat.add_zero] at hm
  have hle : (extended G F).card + (bases (F \ B) \ J).card + J.card ≤
      6 * (books F).card + 3 * singleCount F := by
    have := card_sdiff_add_card_eq_card hJ
    have := singleCount_add F
    omega
  exact (add_le_add hm (le_refl (J.card : ℝ))).trans (by exact_mod_cast hle)

abbrev Policy (G : SimpleGraph V) (F B : GroupFamily (Sym2 V))
    (J : Finset (Sym2 V)) (aux : ℕ) :=
  Fin (aux+1) → (x : Signs.Cube (Fintype.card V)) → Changes G (initialCut G F B J x)

def surcharge {aux : ℕ} {J : Finset (Sym2 V)} (P : Policy G F B J aux) : ℝ :=
  𝔼 i, 𝔼 x, (P i x).net

theorem bill_split {aux : ℕ} {J : Finset (Sym2 V)} (P : Policy G F B J aux) :
    meanBill (fun i x => (P i x).result) =
      (𝔼 x, ((initialCut G F B J x).card : ℝ)) + surcharge P := by
  simp only [meanBill,surcharge,Changes.result,expect_add_distrib,Fintype.expect_const]


/-- Local funding obligations. Payments may depend on both the auxiliary
outcome and the vertex bits. The common-coin credit of one on tails for
each inputless block is excluded from the single and joint corrections. -/
structure Charges {J : Finset (Sym2 V)} {aux : ℕ}
    (head tail : Policy G F B J aux) (L : Ledger (singleCount F) J.card) (k : ℕ) where
  single : Bool → Fin (singleCount F) → Fin (aux+1) → Signs.Cube (Fintype.card V) → ℝ
  joint : Bool → Fin J.card → Fin (aux+1) → Signs.Cube (Fintype.card V) → ℝ
  fundH : ∀ i x, (head i x).net ≤ (∑ s, single true s i x) + ∑ j, joint true j i x
  fundT : ∀ i x, (tail i x).net + k ≤ (∑ s, single false s i x) + ∑ j, joint false j i x
  cost : ∀ s, 72 * (𝔼 i, 𝔼 x, single true s i x) +
    44 * (𝔼 i, 𝔼 x, single false s i x) ≤ L.cost s
  ticket : ∀ j, 72 * (𝔼 i, 𝔼 x, joint true j i x) +
    44 * (𝔼 i, 𝔼 x, joint false j i x) ≤ L.joint j

theorem Charges.funded {J : Finset (Sym2 V)} {aux k : ℕ} {head tail : Policy G F B J aux}
    {L : Ledger (singleCount F) J.card} (C : Charges head tail L k) :
    72 * surcharge head + 44 * (surcharge tail + k) ≤
      (∑ s, L.cost s) + ∑ j, L.joint j := by
  have h₁ := expect_le_expect (s := univ) (fun i _ =>
    expect_le_expect (s := univ) (fun x _ => C.fundH i x))
  have h₂ := expect_le_expect (s := univ) (fun i _ =>
    expect_le_expect (s := univ) (fun x _ => C.fundT i x))
  simp only [expect_add_distrib,expect_sum_comm,Fintype.expect_const] at h₁ h₂
  have h₃ := sum_le_sum (s := univ) (fun s _ => C.cost s)
  have h₄ := sum_le_sum (s := univ) (fun j _ => C.ticket j)
  simp only [sum_add_distrib,← mul_sum] at h₃ h₄
  unfold surcharge
  linarith only [h₁,h₂,h₃,h₄]

/-- The remaining construction problem. The numerical inputs concern
specific purchases, single incidences, or a single released base. -/
structure Program (G : SimpleGraph V) (F : GroupFamily (Sym2 V)) where
  optimal : IsOptimal (triangles G) F
  blocks : GroupFamily (Sym2 V)
  blocks_sub : blocks ⊆ books F
  extra : PageGroup (Sym2 V) → Sym2 V
  closing : ∀ g ∈ blocks, extra g ∈ closings G g ∧ extra g ∉ occupied F
  initial : (extended G F).card + (bases (F \ blocks)).card ≤ 3 * F.card + 3 * (books F).card
  released : Finset (Sym2 V)
  released_sub : released ⊆ bases (F \ blocks)
  k : ℕ
  count : (supplement G F).card ≤ released.card + k
  repairs : Repairs G F
  ledger : Ledger (singleCount F) released.card
  savings : (∑ s, ledger.saving s) ≤ (repairs.omitEdges.card : ℝ) - repairs.buy.card
  aux : ℕ
  head : Policy G F blocks released aux
  tail : Policy G F blocks released aux
  charges : Charges head tail ledger k

/-- A six-edge local dichotomy suffices for the full deficit coefficient 16. -/
def Program.comparison (P : Program G F)
    (geometry : ResidualDichotomy (triangles G) F (books F \ P.blocks)) :
    Comparison (triangles G) F := by
  have det := P.repairs.cover P.optimal P.blocks_sub P.closing geometry
  refine ⟨P.optimal,(supplement G F).card,P.released.card,P.k,P.count,P.ledger,det.choose,
    det.choose_spec.trans (sub_le_sub_left P.savings _),P.aux,Fintype.card V,
    fun i x => (P.head i x).result,fun i x => (P.tail i x).result,?_⟩
  rw [bill_split,bill_split]
  linarith only [initial_mean P.released_sub P.initial,P.charges.funded]

/-- The missing step for the main theorem, stated without referring to
the cover number, the desired inequality, or a choice of optimum. -/
def HasProgram (G : SimpleGraph V) : Prop := ∃ F, Nonempty (Program G F)

end
end Tuza
