import Tuza.SpecialPayment
import Tuza.SpecialSelection
import Tuza.Assign

/-! # The full cut with special bases

Use the original coloring for defining the lists, releases and block
payments. Only the compulsory-edge payment on heads changes. The
source-based version supplies the required distinctness of inputs.
-/
namespace Tuza.NormalBlocks
open Finset FullCut Components
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {B O J : GroupFamily (Sym2 V)} {X : Finset (Finset (Sym2 V))}
    (N : NormalBlocks G O B) (C : ColorPlan G (B ∪ O)) (hb : C.B = B)
    (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)

include N

theorem available_extended (h : C.Structural) :
    extended G (B ∪ O) ⊆ (N.partialPlan C hb hm h).available := by
  rw [N.all_edges]
  intro e he
  rcases mem_union.mp he with he|he
  · obtain ⟨i,hi,hei⟩ := mem_biUnion.mp he
    let j : B := ⟨i,hi⟩
    refine mem_union_right _ (mem_biUnion.mpr ⟨B.equivFin j,mem_univ _,?_⟩)
    change e ∈ (N.realize (B.equivFin.symm (B.equivFin j))).choose.edges
    rw [(N.realize _).choose_spec.2.1,Equiv.symm_apply_apply]
    exact hei
  refine mem_union_left _ ?_
  change e ∈ C.compulsory ∪ C.blue
  by_cases hc : e ∈ C.compulsory
  · exact mem_union_left _ hc
  refine mem_union_right _ (mem_sdiff.mpr ⟨?_,hc⟩)
  rw [hb,N.ordinary_eq]
  exact he

theorem safe_special (h : C.Structural) (M : C.SpecialBooks J) :
    (N.partialPlan C hb hm h).SafeOnHeads (bases J) := by
  intro T ht hJ
  by_cases he : T ⊆ extended G (B ∪ O)
  · exact .inr (he.trans (N.available_extended C hb hm h))
  exact .inl (M.full_extra N.optimal ht hJ he).2

include hb hm

theorem special_cut (hinj : C.DistinctInputs) (M : C.SpecialBooks J) :
    4 * coveringNumber G + 2*(C.release.card + (inputless G O B).card) + J.card ≤
      10 * (B ∪ O).card + 2*(books (B ∪ O)).card := by
  have h := ColorPlan.structural N.optimal hinj
  have hcut := (N.partialPlan C hb hm h).special_cut (M.compulsory N.optimal.feasible)
    (N.safe_special C hb hm h M)
  rw [M.card_bases N.optimal.feasible] at hcut
  have hbook : books (B ∪ O) = B ∪ books O := by
    have hN := N.book
    unfold books at hN ⊢
    rw [filter_union,hN]
  have hdis : Disjoint B (books O) := N.apart.mono_right (filter_subset _ _)
  have hv : (books (B ∪ O)).card = B.card + (books O).card := by
    rw [hbook,card_union_of_disjoint hdis]
  have := singleCount_add (B ∪ O)
  omega

/-- All closed strong singles, plus any subset of the qualifying fans,
save a quarter unit each in the full fair cut. -/
theorem selection_cut (hinj : C.DistinctInputs) (hr : C.release.card = (supplement G O).card)
    (M : C.SpecialSelection X) :
    4 * coveringNumber G + 2*(supplement G (B ∪ O)).card + X.card ≤
      10 * (B ∪ O).card + 2*(books (B ∪ O)).card := by
  have hcut := N.special_cut C hb hm hinj (M.specialBooks N.optimal hinj)
  rw [M.count N.optimal.feasible] at hcut
  have := N.supplement_bound
  omega

theorem special_all (A : Sources G O) (hr : C.release = (supplement G O).image A.source) :
    4 * coveringNumber G + 2*(supplement G (B ∪ O)).card + C.specialSingles.card ≤
      10 * (B ∪ O).card + 2*(books (B ∪ O)).card :=
  N.selection_cut C hb hm (C.distinct_of_sources N.optimal.feasible A hr)
    ((congrArg card hr).trans (card_image_of_injOn A.inj)) C.chooseAll

theorem special_six (A : Sources G O) (hr : C.release = (supplement G O).image A.source) :
    5 * coveringNumber G + 7 * deficit (triangles G) +
      (supplement G (B ∪ O)).card + C.specialSingles.card ≤ 13 * packingNumber G := by
  have hcut := N.special_all C hb hm A hr
  have hdet := N.optimal.deterministic_six
  have hp : (B ∪ O).card ≤ packingNumber G :=
    N.optimal.feasible.card_le_nu (triangles_triple G)
  rw [deficit_eq N.optimal]
  unfold packingNumber at *
  omega

omit hb hm in
/-- In the nonempty vertex case, construct the full coloring and the
special bases and prove both bounds for that coloring. -/
theorem exists_special_cut (hn : Nonempty V) :
    ∃ C : ColorPlan G (B ∪ O), C.B = B ∧
      C.marks = B.biUnion (blockSet G) \ supplement G O ∧
      C.release.card = (supplement G O).card ∧ C.DistinctInputs ∧
      (4 * coveringNumber G + 2*(supplement G (B ∪ O)).card + C.specialSingles.card ≤
        10 * (B ∪ O).card + 2*(books (B ∪ O)).card) ∧
      5 * coveringNumber G + 7 * deficit (triangles G) +
        (supplement G (B ∪ O)).card + C.specialSingles.card ≤ 13 * packingNumber G := by
  obtain ⟨A⟩ := N.sources
  obtain ⟨P,hb,hm,hr⟩ := N.coloring_for A hn
  exact ⟨P,hb,hm,(congrArg card hr).trans (card_image_of_injOn A.inj),
    P.distinct_of_sources N.optimal.feasible A hr,N.special_all P hb hm A hr,
    N.special_six P hb hm A hr⟩

end Tuza.NormalBlocks
