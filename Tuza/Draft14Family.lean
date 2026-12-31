import Tuza.Draft14Contact

/-! # §14. A common draw for I, P, O and M

The output covers all internal contacts, including those with a
dispensable end, without any payment condition on later classes.
The boundary identifies both the branch and the other single.
-/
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

def classOf (i : Fin (singleCount F)) : Prop :=
  C.Overlapping (X.entry i) ∨ C.OuterDesignations (X.entry i)

include h in
theorem payI (H : C.Overlapping (X.entry i)) : Row X P D U i := by
  obtain ⟨e,f,r,H⟩ := H
  obtain ⟨a,p,k,A⟩ := two_entries H.single H.left H.two H.first
  obtain ⟨d,q,l,B⟩ := two_entries H.single H.right H.two' H.second
  have hs : C.WithConsent (X.entry i) (consent X D U i X.noRequests) (667/8) := by
    refine ⟨fun _ _ => commonBuy e a p f d q r,?_,?_⟩
    · simp only [Tuza.Requests.bill,Tuza.Requests.price,Fintype.expect_const]
      exact A.price h B H.single H.left H.right H.diff
    intro K b σ c s T g m I hn hd
    apply False.elim
    refine (A.cover B ?_ hn) hd
    rcases H.only I with rfl|rfl
    · exact .inl ⟨I.2.2.2.1,H.fixed I⟩
    exact .inr ⟨I.2.2.2.1,H.fixed' I⟩
  refine ⟨X.noRequests,_,by rw [X.no_orders]; norm_num,
    hs.on_list (U := C.basicTriangles e ∪ C.basicTriangles f) ?_ ?_⟩
  · intro K σ c T g m I _
    rcases H.only I with rfl|rfl
    · exact mem_union_left _ (H.fixed I)
    exact mem_union_right _ (H.fixed' I)
  have h₁ : (C.basicTriangles e).card = 2 := H.two
  have h₂ : (C.basicTriangles f).card = 2 := H.two'
  have := card_union_le (C.basicTriangles e) (C.basicTriangles f)
  omega

abbrev Coin (V : Type*) := Draw (ContactIndex V)

def Boundary (Q : X.Orders) (Y : Coin V → C.MarkBuy) : Prop :=
  ∀ s (K : C.BlockKit) b σ c, ∀ i ∈ D, ∀ T e k, C.Incidence (X.entry i) T e k →
    ¬ K.secured b σ c T → Disjoint T (Y s b σ c) →
    (X.ToRegular i T ∧ X.fulfills i T Q b) ∨
    (OpenTriad G F T ∧ ∃ j ∈ X.outsideSites, j ∉ D ∧ j ≠ i ∧
      (∃ f, C.Incidence (X.entry j) T f k) ∧
      (b = false ∨ (b = true ∧ U i T b s ∧ ∃ g, C.AtM (X.entry i) g ∧ T ∈ C.basicTriangles g)))

include h hi in
theorem joint (hu : Sufficient X D U) (ho : D ⊆ X.outsideSites)
    (hd : ∀ i ∈ D, classOf X i) :
    ∃ (Q : X.Orders) (Y : Coin V → C.MarkBuy) (u : Coin V → C.MarkTally),
      (∀ s, C.MarkBound (Y s) (u s) 12 D.card) ∧
      (𝔼 s, C.tallyWeight (u s)) + X.totalOrders P Q ≤ 86 * D.card ∧
      Boundary X D U Q Y := by
  have hh (i : D) : Row X P D U i := by
    rcases hd i i.property with hi'|hi'
    · exact payI X h P D U hi'
    exact ordinary X h hi P D U hu i.property hi'
  unfold Row LocalConsent at hh
  choose Q p hp Y hy hl hc using hh
  let Z (s : Coin V) (i : D) : C.MarkBuy := fun b _ c => Y i b s c
  let u (s : Coin V) (i : D) : C.MarkTally := fun b _ c => (Y i b s c).card
  refine ⟨X.combineOrders Q,fun s => MarkBuy.pack (Z s),
    fun s b σ c => ∑ i, u s i b σ c,?_,?_,?_⟩
  · intro s
    have hb (i : D) : C.MarkBound (Z s i) (u s i) 12 1 :=
      MarkBound.exact_size fun _ => (hl i s).map Finset.card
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
  have miss (j : D) : Disjoint T (Y j b s c) :=
    hm.mono_right (subset_biUnion_of_mem (fun j => Z s j b σ c) (mem_univ j))
  obtain ⟨ht,ha⟩ := hc ⟨i,hi'⟩ K b σ c s T e k I hn (miss _)
  by_cases nr : X.ToRegular i T
  · exact .inl ⟨nr,X.fulfill_lift (B := Q) ⟨i,hi'⟩ ha.1⟩
  obtain ⟨j,hj,hne,f,r,_,_,J⟩ := X.opposite_outside h I ht nr
  have hout : j ∉ D := by
    intro hj'
    have hx := (hc ⟨j,hj'⟩ K b σ c s T f k J hn (miss _)).2
    exact no_pass_back X h D U ho hi' hj' hne I J ha hx
  exact .inr ⟨ha.2.1,j,hj,hout,hne,⟨f,J⟩,
    external X h D U I hout hne (X.incident_meets J) nr ha⟩

end Draft14
end
end Tuza.ColorPlan.RegularIndex
