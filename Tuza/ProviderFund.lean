import Tuza.ProviderLong
import Tuza.SupplyContract

/-! # Only providers outside the private payments need a separate purchase -/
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



variable (E : Edges V) (R : SiteSet F)

def providerCost : ℝ := 58 * E.card + 11 * (X.givers \ X.outsiders X.paidSitesAll).card

def localProviders := X.givers ∩ X.outsiders X.paidSitesAll

theorem external_providers : X.givers \ X.localProviders = X.givers \ X.outsiders X.paidSitesAll := by
  ext i
  simp only [localProviders,mem_sdiff,mem_inter]
  tauto

include h hi in
theorem provider_supply (he : E ⊆ C.blue) :
    ∃ Y : C.MarkBuy, (markBill (C := C) Y : ℝ) ≤ X.providerCost E ∧
      ∀ b σ c T, X.publicDue E X.localProviders b T → ¬K.secured b σ c T → ¬Disjoint T (Y b σ c) := by
  have hh := fun i : ↥(X.givers \ X.localProviders) => X.give_small h hi K (mem_sdiff.mp i.property).1
    (fun hn => (mem_sdiff.mp i.property).2 (mem_inter.mpr ⟨X.double_sub hn,X.double_out h hi hn⟩))
  choose Y hY hZ using hh
  let W := sharedPay (C := C) E
  let Z := MarkBuy.pack (C := C) Y
  have hw : markBill (C := C) W ≤ 58 * E.card := by
    refine (MarkBuy.pack_bound (C := C)
      (fun a : E => fun _ _ => longCross a.val)).trans ?_
    have hh (a : E) : markBill (C := C) (fun _ _ => longCross a.val) = 58 :=
      longCross_bill C (h.feasible.occupied_edges (in_old_support (mem_sdiff.mp (he a.property)).1))
    simp [hh,mul_comm]
  have hz : markBill (C := C) Z ≤ 11 * (X.givers \ X.outsiders X.paidSitesAll).card := by
    refine (MarkBuy.pack_bound (C := C) Y).trans
      ((sum_le_sum (fun i _ => hY i)).trans ?_)
    simp [X.external_providers,mul_comm]
  refine ⟨fun b σ c => W b σ c ∪ Z b σ c,?_,?_⟩
  · have hp := (Rat.cast_le (K := ℝ)).mpr
      ((MarkBuy.union_bound (C := C) W Z).trans (add_le_add hw hz))
    push_cast at hp
    unfold providerCost
    linarith only [hp]
  rintro b σ c T (hT|⟨rfl,i,hi,hT⟩) hs hd
  · exact shared_hits K he hT hs (hd.mono_right subset_union_left)
  refine hZ ⟨i,hi⟩ σ c T hT hs ((hd.mono_right subset_union_right).mono_right ?_)
  exact fun _ ha => mem_biUnion.mpr ⟨⟨i,hi⟩,mem_univ _,ha⟩

end
end Tuza.ColorPlan.RegularIndex

