import Tuza.UniformBound
import Tuza.DuoSelected
import Tuza.MultipleScale

/-! # Keeping the joint page rule at every exceptional site -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {d p q l m a : Sym2 V}


include h hi
theorem selected_fallback (Z : C.KLabels X.shortMembers) (hu : i ∈ X.claimPending) : X.MarkClaim K P X.paidSitesAll (X.selectedRule Z) i (203/2) := by
  have hw := X.claim_pending_sub hu
  rcases X.outer_pending h hi hw with A|⟨e,f,g,r,t,A,J,hb⟩|⟨e,f,g,r,t,A⟩|
      ⟨e,f,g,r,q,d,t,A,J,ho,_⟩|⟨u,v,x,he,A,hg⟩|⟨e,f,g,r,p,A,hg,hb,B,hp⟩
  · exact X.duo_claim_mono K P X.paidSitesAll (X.selectedRule Z) (X.patterns_direct K P X.paidSitesAll (X.selectedRule Z) A) (by norm_num)
  · exact X.duo_claim_mono K P X.paidSitesAll (X.selectedRule Z) (X.fifth_light h hi K P X.paidSitesAll (X.selectedRule Z) A J hb) (by norm_num)
  · exact X.duo_selected h hi K P Z A (X.pending_facts (X.page_pending_sub hw)).2.2.1
  · exact X.duo_claim_mono K P X.paidSitesAll (X.selectedRule Z) (X.growing_direct h hi K P X.paidSitesAll (X.selectedRule Z) hu A J ho) (by norm_num)
  · exact X.multiple_repriced h hi K P he A hg Z
  exact X.duo_claim_mono K P X.paidSitesAll (X.selectedRule Z) (X.narrow_direct h hi K P X.paidSitesAll (X.selectedRule Z) hu A hg hb B hp) (by norm_num)

end
end Tuza.ColorPlan.RegularIndex


namespace Tuza
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O J : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {e f r : Sym2 V} {T E P : Edges V} {c : V → Bool}


open Components
namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
   (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
   (K : C.BlockKit) {σ : C.B → Fin 3}
include N hb

variable (X : C.RegularIndex) (hi : C.DistinctInputs)
    (hr : C.release.card = (supplement G O).card)
include hm hi hr



variable [Nonempty V]
include X in
theorem selected_deficit_485 :
    191 * coveringNumber G + 221 * deficit (triangles G) ≤ 485 * packingNumber G := by
  have H := N.compare_uniform hb hm X hi hr (z := 31/2) (by norm_num)
    (fun K P L i hu => by
      rw [show (86:ℝ) + 31/2 = 203/2 by norm_num]
      exact X.selected_fallback N.optimal hi K P L hu)
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [H, Nat.cast_nonneg (α := ℝ) (supplement G (B ∪ O)).card,
    Nat.cast_nonneg (α := ℝ) X.sites.card, Nat.cast_nonneg (α := ℝ) X.moveSites.card,
    Nat.cast_nonneg (α := ℝ) X.fanMembers.card]

end NormalBlocks

theorem bound485_deficit (G : SimpleGraph V) :
    191 * coveringNumber G + 221 * deficit (triangles G) ≤ 485 * packingNumber G := by
  by_cases hn : (triangles G).Nonempty
  · obtain ⟨t,ht⟩ := hn
    obtain ⟨v,_⟩ := (mem_triangles G).mp ht
    let _ : Nonempty V := ⟨v⟩
    obtain ⟨F,h⟩ := exists_optimal (triangles G)
    obtain ⟨O,B,N,_⟩ := h.normalized ⟨v⟩
    obtain ⟨Y⟩ := N.sources
    obtain ⟨C,hb,hm,hr⟩ := N.coloring_for Y ⟨v⟩
    obtain ⟨X⟩ := C.regularIndex N.optimal.feasible
    exact N.selected_deficit_485 hb hm X (C.distinct_of_sources N.optimal.feasible Y hr)
      ((congrArg card hr).trans (card_image_of_injOn Y.inj))
  have h0 : IsCover (triangles G) ∅ := fun t h => False.elim (hn ⟨t,h⟩)
  have hc : coveringNumber G ≤ 0 := h0.tau_le
  have h5 := thirteen_fifths_deficit G
  omega

theorem bound485 (G : SimpleGraph V) :
    191 * coveringNumber G ≤ 485 * packingNumber G :=
  (Nat.le_add_right _ _).trans (bound485_deficit G)

end
end Tuza


