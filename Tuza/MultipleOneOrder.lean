import Tuza.MultipleDemands

/-! # Contract for a single requested arm of the linked pair (§16) -/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open FullCut
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
  {U : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}


namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}


variable (M : Contract C)

theorem regular_unit (he : X.entry i = S) (hn : (X.enabledBasic P S f).card ≤ 1) :
    X.regularPrice P (X.entry i) f ≤ 4 := by
  rw [he]
  apply (X.regular_price_le P S f).trans
  exact_mod_cast (show 4 * (X.enabledBasic P S f).card ≤ 4 by omega)

include h hinj in
theorem linked_one (he : X.entry i = S) (hf : f ∈ S) (hg : g ∈ S)
    (hl : ∀ T e k, C.Incidence S T e k → e = f ∨ e = g)
    (H : K.HomeCost S (165/4)) (ha : C.OnlySingles S g)
    (hn : (X.enabledBasic P S g).card ≤ 1)
    (hx : (C.basicTriangles f).card + (C.exteriorBases f).card ≤ 4)
    (hy : (C.exteriorBases g).card ≤ 2)
    (hm : X.LinkedOrders M i f g) (ho : ¬(X.askedBasics M i g).Nonempty)
    (hs : X.holdsOthers D M i g) :
    X.ContractClaim K P D L M i (86 + 39/4) := by
  have hS : {S} ∈ F := he ▸ X.entry_single i
  have ht := all_lights hS hg (ha.free h.feasible hS hg)
  rw [card_exteriorOptions hS hg,←he] at ht
  obtain ⟨R,_,hr,hfee,hd⟩ := TicketSite.light_receipt h.feasible (X.entry_single i) ht.1
  have hv : C.basicTriangles f ∪ C.exteriorBases f ⊆ C.fullTriangles f :=
    union_subset (C.basic_sub_full _) (fun _ ht => base_sub_full h.feasible C _ (mem_exteriorBases.mp ht).1)
  obtain ⟨Z,_,hc,hZ⟩ := duo_purchase h.feasible hS hf hv
  have hcost : 72 * (𝔼 c, ((Z c).card : ℚ)) ≤ 135/4 := by
    exact hc.trans ((mul_le_mul_of_nonneg_left
      (duo_rate ((card_union_le _ _).trans hx)) (by norm_num)).trans (by decide +kernel))
  refine X.contract_home K P D L M he R hr Z H
    (X.regular_set h hinj K P D L (he.symm ▸ hg : g ∈ X.entry i)) ?_ ?_ ?_
  · intro w s b c T hT σ hu
    obtain ⟨rfl,ht⟩ := X.linked_order_left M hm ho w s b c T hT
    exact ⟨rfl,hZ K σ c _ (mem_union_left _ ht) hu⟩
  · intro σ c T e k I hq hu hb
    have hj := (I.at_outer h.feasible hu).1
    rcases hl T e k I with rfl|rfl
    · exact (hZ K σ c T (mem_union.mpr (hj.imp I.basic I.option)) hu hb).elim
    rcases hj with hk|hk
    · exact .inr ((hs T (I.basic hk) (fun ht => ho ⟨T,ht⟩)).imp_left fun hh => ⟨rfl,I.basic hk,hh⟩)
    exact .inl (hd K σ c T (I.option hk) hu)
  have hext : ((C.exteriorBases g).card : ℚ) ≤ 2 := by exact_mod_cast hy
  have hfee' : R.fee ≤ 27/2 := by rw [hfee]; linarith only [ht.2,hext]
  have hfee'' := (Rat.cast_le (K := ℝ)).mpr hfee'
  have hcost' := (Rat.cast_le (K := ℝ)).mpr hcost
  push_cast at hfee'' hcost' ⊢
  linarith only [hfee'',hcost',X.regular_unit P he hn]

end RegularIndex
end
end Tuza.ColorPlan
