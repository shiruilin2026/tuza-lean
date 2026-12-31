import Tuza.CarePages

/-! # Splits and regular orders with an additional common payer -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests
open Tuza.Credits (Permission)
variable (P : X.Plans)
open Credits (bit)
variable (K : C.BlockKit) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable (H : GroupLaw V)


variable (R' : ∀ i, C.TicketSite (X.entry i))
  (Q' : Fin (singleCount F) → X.Orders)
  (B' : Fin (singleCount F) → Draw (ContactIndex V) → C.MarkBuy)
  (s : Draw (ContactIndex V))

def packDraw (D : Finset (Edges V))
    (B : Fin (singleCount F) → Draw (ContactIndex V) → C.MarkBuy)
    (s : Draw (ContactIndex V)) : C.MarkBuy :=
  MarkBuy.pack (C := C) fun j : X.outsiders D => B j s

def DrawClose (Q : X.Orders) (A : C.MarkBuy) :=
  ∀ b σ c, ∀ i ∈ X.outsideSites, X.entry i ∉ D → ∀ T e k,
    C.Incidence (X.entry i) T e k → ¬ C.Dispensable (X.entry i) T →
      ¬ K.secured b σ c T → Disjoint T (A b σ c) →
      (X.ToRegular i T ∧ X.fulfills i T Q b) ∨
      ((b = false ∨ ¬ X.Delegates D H i T) ∧ ∃ U ∈ D, ¬C.Dispensable U T ∧ ∃ f r, C.Incidence U T f r)

include h

theorem pass_claim {A : Bool → (V → Bool) → Edges V} {Y : C.MarkBuy} (ha : X.FixedPay A)
    (hc : Honors K Y (X.claimList (X.outsiders D) R'))
    (H' : ∀ i ∈ X.outsiders D, X.ClaimDraw K D H i (R' i) (Q' i) (B' i)) :
    X.DrawClose K D H (X.combineOrders (fun j : X.outsiders D => Q' j))
      (fun b σ c => (A b c ∪ X.packDraw D B' s b σ c) ∪ Y b σ c) := by
  intro b σ c i hi hout T e k I hd hn hdis
  have away (i) (hi : i ∈ X.outsiders D) : Disjoint T (B' i s b σ c) :=
    ((hdis.mono_right subset_union_left).mono_right subset_union_right).mono_right
      (subset_biUnion_of_mem (fun j : X.outsiders D => B' j s b σ c) (mem_univ ⟨i,hi⟩))
  have inside (j) (hj : j ∈ X.outsideSites) (hu : X.entry j ∉ D) {f r}
      (J : C.Incidence (X.entry j) T f r) (hD : ¬C.Dispensable (X.entry j) T) :
      j ∈ X.outsiders D := by
    refine mem_filter.mpr ⟨?_,hu⟩
    by_contra hout
    exact ha K b σ c j hj hout T f r J hD hn (hdis.mono_right (Subset.trans subset_union_left subset_union_left))
  have hi' := inside i hi hout I hd
  have accept (j) (hj : j ∈ X.outsiders D) {f r}
      (J : C.Incidence (X.entry j) T f r) (hD : ¬C.Dispensable (X.entry j) T) :=
    ((H' j hj b σ c s T f r J hD hn (away j hj)).resolve_left
      (fun hZ => hc b σ c T (.inl hZ) hn (hdis.mono_right subset_union_right))).resolve_left
        (fun hZ => hc b σ c T (.inr ⟨j,hj,hZ⟩) hn (hdis.mono_right subset_union_right))
  obtain ⟨hf,hg⟩ := accept i hi' I hd
  by_cases ht : X.ToRegular i T
  · exact .inl ⟨ht,X.fulfill_lift (B := fun j : X.outsiders D => Q' j) ⟨i,hi'⟩ hf⟩
  obtain ⟨⟨j,hj,hm,hD,f,r,J⟩,hG⟩ := hg ht
  rw [X.near_iff h D I hm J] at hG
  by_cases hu : X.entry j ∈ D
  · rw [ite_eq_left hu] at hG
    exact .inr ⟨hG,_,hu,hD,f,r,J⟩
  rw [ite_eq_right hu] at hG
  have hj' := inside j hj hu J hD
  have hg' := X.no_partner_regular h J hi (Ne.symm hm) (X.incident_meets I)
  have hb := ((accept j hj' J hD).2 hg').2
  rw [X.near_iff h D J (Ne.symm hm) I,ite_eq_right hout] at hb
  change allow .mutual (X.splitSide j T) b (s T) at hb
  rw [X.split_opposite h I (X.incident_meets J) hm,mutual_exclusive] at hb
  exact False.elim (hb hG)


end
end Tuza.ColorPlan.RegularIndex
