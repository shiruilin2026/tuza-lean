import Tuza.Draft21M

/-! §14 payments with retained witnesses for §18. We keep the
priority join so that an endpoint in §21 can be read directly. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans)

namespace Draft14
open Tuza.Requests
open Tuza.Credits (Permission bit)
variable (D : Finset (Fin (singleCount F))) {i j : Fin (singleCount F)}
    {T R W Z : Edges V} {e f r k : Sym2 V}

variable (U : Supply F)


variable {J : Type*} [Fintype J] {A : C.TicketSheet J} (L : A.Reserve)

def Protected (Q : X.Orders) (Y : Coin V → C.MarkBuy) : Prop :=
  ∀ s (K : C.BlockKit) b σ c, ∀ i ∈ D, ∀ T e k, C.Incidence (X.entry i) T e k →
    ¬ K.secured b σ c T → ¬A.safe L (Y s) b σ c T →
    (X.ToRegular i T ∧ X.fulfills i T Q b) ∨
    (∃ j ∈ X.outsideSites, j ∉ D ∧ j ≠ i ∧ ∃ f r,
      C.PriorityJoin (X.entry i) (X.entry j) e f r ∧ T = {e,f,r} ∧
      (b = false ∨ (b = true ∧ U i T b s ∧ ∃ g, C.AtM (X.entry i) g ∧ T ∈ C.basicTriangles g)))

include h hi in
theorem protected14 (hf : ∀ i ∈ D, ∀ j, (A.row j).role = .both → (A.row j).demand ∉ X.entry i)
    (hu : Sufficient X D U) (ho : D ⊆ X.outsideSites)
    (hd : ∀ i ∈ D, classOf X i) :
    ∃ (Q : X.Orders) (Y : Coin V → C.MarkBuy) (u : Coin V → C.MarkTally),
      (∀ s, C.MarkBound (Y s) (u s) 12 D.card) ∧
      (𝔼 s, C.tallyWeight (u s)) + X.totalOrders P Q ≤ 86 * D.card ∧
      Protected X D U L Q Y := by
  have hh (i : D) : Row X P D U i := by
    rcases hd i i.property with hi'|hi'
    · exact payI X h P D U hi'
    exact ordinary X h hi P D U hu i.property hi'
  unfold Row LocalConsent at hh
  choose Q p hp Y hy hl hc using hh
  let Z (s : Coin V) (i : D) : C.MarkBuy := fun b _ c =>
    DraftRow.record G F (X.entry i) b (Y i b s c)
  let u (s : Coin V) (i : D) : C.MarkTally := fun b _ c => (Y i b s c).card
  refine ⟨X.combineOrders Q,fun s => MarkBuy.pack (Z s),
    fun s b σ c => ∑ i, u s i b σ c,?_,?_,?_⟩
  · intro s
    have hb (i : D) : C.MarkBound (Z s i) (u s i) 12 1 :=
      DraftRow.record_bill (X.entry i) (Y := fun b _ c => Y i b s c)
        (MarkBound.exact_size fun _ => (hl i s).map Finset.card)
    simpa using MarkBound.pack hb
  · have he (i : D) : (𝔼 s, C.tallyWeight (u s i)) + X.totalOrders P (Q i) ≤ 86 := by
      have hv : (𝔼 s, C.tallyWeight (u s i)) = (Tuza.Requests.bill (Y i) : ℝ) := by
        simp only [u,tallyWeight,Fintype.expect_const,split_expectation]
      rw [hv,add_comm]
      exact (add_le_add le_rfl (Rat.cast_le.mpr (hy i))).trans (hp i)
    have hs := sum_le_sum (s := univ) fun i _ => he i
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe] at hs
    simp only [C.tally_sum,expect_sum_comm]
    linarith only [hs,X.combineOrders_price P Q]
  intro s K b σ c i hi' T e k I hn hm
  have miss (j : D) (p : Sym2 V) (H : C.Incidence (X.entry j) T p k) :
      Disjoint T (Y j b s c) := by
    by_contra hhit
    exact hm (DraftRow.record_safe h L (hf j j.property) (X.entry_single j) H hn hhit
      (subset_biUnion_of_mem (fun j => Z s j b σ c) (mem_univ j)))
  obtain ⟨ht,ha⟩ := hc ⟨i,hi'⟩ K b σ c s T e k I hn (miss ⟨i,hi'⟩ e I)
  by_cases nr : X.ToRegular i T
  · exact .inl ⟨nr,X.fulfill_lift (B := Q) ⟨i,hi'⟩ ha.1⟩
  obtain ⟨j,hj,hne,f,r,W,he,J⟩ := X.opposite_outside h I ht nr
  have hout : j ∉ D := by
    intro hj'
    have hx := (hc ⟨j,hj'⟩ K b σ c s T f k J hn (miss ⟨j,hj'⟩ f J)).2
    exact no_pass_back X h D U ho hi' hj' hne I J ha hx
  have hr : r ∉ extended G F := by
    obtain ⟨a,ha,hn⟩ := ha.2.1
    rw [he,mem_insert,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact False.elim (hn (mem_union_left _ (IsFeasible.single_sub W.first W.left)))
    · exact False.elim (hn (mem_union_left _ (IsFeasible.single_sub W.second W.right)))
    exact hn
  exact .inr ⟨j,hj,hout,hne,f,r,⟨W.first,W.second,W.left,W.right,hr,W.triad⟩,he,
    external X h D U I hout hne (X.incident_meets J) nr ha⟩

end Draft14
end
end Tuza.ColorPlan.RegularIndex

