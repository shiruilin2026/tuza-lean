import Tuza.Construction
import Tuza.CreditsLedger

/-!
# Omission plans as graph repairs (§§11, 12, 22)

The same dual masses control the deterministic savings and the regular part
of the cut ledger. Once the choices account for all exposed triangles, the
rounded plan gives an actual repair set and proves the ledger savings bound.
-/

namespace Tuza.Credits
open Finset
noncomputable section

variable {V R : Type*} [DecidableEq V] [Fintype V] [Fintype R]
  {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {s J : ℕ}
  {regular : Finset (Fin s)} {owner : R → regular} {e f : R → Sym2 V}

/-- Edges that could be omitted, and the choices that need to be covered
when those omissions are made. Other savings, such as latent omissions,
are kept separate. -/
structure RepairLists (G : SimpleGraph V) (F : GroupFamily (Sym2 V))
    (owner : R → regular) (e f : R → Sym2 V) where
  unused : regular → Sym2 V
  distinct : Function.Injective unused
  old : ∀ i, unused i ∈ core F
  otherOmit : Finset (Sym2 V)
  otherBuy : Finset (Sym2 V)
  sub : otherOmit ⊆ core F
  separate : ∀ i, unused i ∉ otherOmit
  exposed : ∀ T ∈ triangles G, ¬ Disjoint T (core F) →
    Disjoint T (core F \ (univ.image unused ∪ otherOmit)) →
    Disjoint T (supplement G F) →
    ¬ Disjoint T otherBuy ∨ ∃ r, unused (owner r) ∈ T ∧ e r ∈ T ∧ f r ∈ T

namespace RepairLists

variable (L : RepairLists G F owner e f) (P : RegularPlan owner e f)

/-- The plan may omit only some of the eligible unused edges. A triangle
still exposed after this restriction must have its listed owner omitted. -/
def repairs : Repairs G F where
  omitEdges := P.omitted.image L.unused ∪ L.otherOmit
  buy := P.bought ∪ L.otherBuy
  sub := by
    refine union_subset ?_ L.sub
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact L.old i
  exposed := by
    intro T ht hh hd hs
    have hsub : core F \ (univ.image L.unused ∪ L.otherOmit) ⊆
        core F \ (P.omitted.image L.unused ∪ L.otherOmit) :=
      sdiff_subset_sdiff (Subset.refl _)
        (union_subset_union (image_subset_image (subset_univ _)) (Subset.refl _))
    rcases L.exposed T ht hh (hd.mono_right hsub) hs with hb | ⟨r,ho,he,hf⟩
    · exact fun h => hb (h.mono_right subset_union_right)
    have hin : L.unused (owner r) ∈ P.omitted.image L.unused ∪ L.otherOmit :=
      by_contra fun h => disjoint_left.mp hd ho (mem_sdiff.mpr ⟨L.old _,h⟩)
    have hi := (mem_union.mp hin).resolve_right (L.separate _)
    have hm : owner r ∈ P.omitted := by
      obtain ⟨i, hi, he⟩ := mem_image.mp hi
      exact (L.distinct he) ▸ hi
    rcases P.protects r hm with h | h
    · exact not_disjoint_iff.mpr ⟨_,he,mem_union_left _ h⟩
    · exact not_disjoint_iff.mpr ⟨_,hf,mem_union_left _ h⟩

theorem net :
    (P.omitted.card : ℝ) - P.bought.card + (L.otherOmit.card - (L.otherBuy.card : ℝ)) ≤
      (L.repairs P).omitEdges.card - ((L.repairs P).buy.card : ℝ) := by
  have hd : Disjoint (P.omitted.image L.unused) L.otherOmit := by
    refine disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact L.separate i hb
  have hu := (Nat.cast_le (α := ℝ)).mpr (card_union_le P.bought L.otherBuy)
  dsimp [repairs]
  rw [card_union_of_disjoint hd, card_image_of_injective _ L.distinct, Nat.cast_add]
  rw [Nat.cast_add] at hu
  linarith only [hu]

theorem ledger_saving (D : Pricing P J)
    (ho : (∑ i : {i : Fin s // i ∉ regular}, D.otherSaving i) ≤
      (L.otherOmit.card : ℝ) - L.otherBuy.card) :
    (∑ i, D.ledger.saving i) ≤
      (L.repairs P).omitEdges.card - ((L.repairs P).buy.card : ℝ) := by
  exact D.saving_le.trans ((add_le_add_right ho _).trans (L.net P))

end RepairLists

/-- The family that would be exposed by making every proposed regular
omission, before putting back the retained unused edges. -/
def exposedRows (G : SimpleGraph V) (F : GroupFamily (Sym2 V))
    (unused : regular → Sym2 V) : Finset (Finset (Sym2 V)) :=
  (triangles G).filter fun T => ¬ Disjoint T (core F) ∧
    Disjoint T (core F \ univ.image unused) ∧ Disjoint T (supplement G F)

/-- A direct graph construction for regular omissions alone. Each exposed
triangle chooses any omitted edge it contains, and the other two edges
become its possible purchases. No classification of these other edges as
book spokes is needed to produce the repairs. Such classification matters
later when bounding the degrees of the enabled neighbors. -/
theorem regular_repairs (unused : regular → Sym2 V) (hd : Function.Injective unused)
    (ho : ∀ i, unused i ∈ core F) :
    let T := exposedRows G F unused
    ∃ (a : T → regular) (b c : T → Sym2 V) (L : RepairLists G F a b c),
      L.unused = unused ∧ L.otherOmit = ∅ ∧ L.otherBuy = ∅ ∧
      (∀ r : T, r.val = {unused (a r), b r, c r}) ∧ Nonempty (RegularPlan a b c) := by
  classical
  intro T
  have hrow (r : T) :
      ∃ i : regular, ∃ b c : Sym2 V, b ≠ c ∧ r.val = {unused i, b, c} := by
    obtain ⟨ht,hh,hs,_⟩ := mem_filter.mp r.property
    obtain ⟨x,hx,hc⟩ := not_disjoint_iff.mp hh
    have hi : x ∈ univ.image unused :=
      by_contra fun h => disjoint_left.mp hs hx (mem_sdiff.mpr ⟨hc,h⟩)
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    have h₂ : (r.val.erase (unused i)).card = 2 := by
      rw [card_erase_of_mem hx, triangles_triple G _ ht]
    obtain ⟨b,c,hbc,heq⟩ := card_eq_two.mp h₂
    exact ⟨i,b,c,hbc,by rw [← heq, insert_erase hx]⟩
  choose a b c hbc heq using hrow
  have hex : ∀ U ∈ triangles G, ¬ Disjoint U (core F) →
      Disjoint U (core F \ (univ.image unused ∪ ∅)) →
      Disjoint U (supplement G F) →
      ¬ Disjoint U ∅ ∨ ∃ r, unused (a r) ∈ U ∧ b r ∈ U ∧ c r ∈ U := by
    intro U hu hh hd hs
    rw [union_empty] at hd
    let r : T := ⟨U, mem_filter.mpr ⟨hu,hh,hd,hs⟩⟩
    right
    refine ⟨r,?_⟩
    change unused (a r) ∈ r.val ∧ b r ∈ r.val ∧ c r ∈ r.val
    rw [heq r]
    simp
  let L : RepairLists G F a b c :=
    ⟨unused,hd,ho,∅,∅,empty_subset _,fun _ => notMem_empty _,hex⟩
  exact ⟨a,b,c,L,rfl,rfl,rfl,heq,regular_plan a b c hbc⟩

/-- Insert a rounded repair plan and the ledger derived from the local
prices into the graph comparison. The assumptions for the cut policies
still concern actual purchases on each outcome. -/
def pricedProgram {U : Finset (Fin (singleCount F))} {a : R → U}
    {b c : R → Sym2 V} {B : GroupFamily (Sym2 V)}
    {extra : PageGroup (Sym2 V) → Sym2 V} {released : Finset (Sym2 V)} {k aux : ℕ}
    (opt : IsOptimal (triangles G) F) (hb : B ⊆ books F)
    (hex : ∀ g ∈ B, extra g ∈ closings G g ∧ extra g ∉ occupied F)
    (initial : (extended G F).card + (bases (F \ B)).card ≤
      3 * F.card + 3 * (books F).card)
    (hsub : released ⊆ bases (F \ B))
    (hcount : (supplement G F).card ≤ released.card + k)
    (L : RepairLists G F a b c) (P : RegularPlan a b c) (D : Pricing P released.card)
    (other : (∑ i : {i : Fin (singleCount F) // i ∉ U}, D.otherSaving i) ≤
      (L.otherOmit.card : ℝ) - L.otherBuy.card)
    (head tail : Policy G F B released aux) (funding : Charges head tail D.ledger k) :
    Program G F where
  optimal := opt
  blocks := B
  blocks_sub := hb
  extra := extra
  closing := hex
  initial := initial
  released := released
  released_sub := hsub
  k := k
  count := hcount
  repairs := L.repairs P
  ledger := D.ledger
  savings := L.ledger_saving P D other
  aux := aux
  head := head
  tail := tail
  charges := funding

end
end Tuza.Credits
