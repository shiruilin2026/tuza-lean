import Tuza.DuoCrossWeighted
import Tuza.CoverMixture

/-! # Comparing the direct, tail and shared prices at a site with two singleton lists -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {α x y z w u v : V}


namespace RegularIndex
open Tuza.Requests
open scoped Classical
variable (X : C.RegularIndex)
  (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

theorem tail_from_net {q : ℝ}
    (A : X.NetClaim K P D L (fun _ _ _ _ _ _ => False) i q) :
    X.TailClaim K P D L i q := by
  obtain ⟨R,Q,A,hq,H,hR⟩ := A
  refine ⟨R,Q,A,hq,?_,hR⟩
  intro w b σ c s T e k I hd hn hh
  exact .inr (((H w).2 b σ c s T e k I hd hn hh).resolve_left fun ⟨_,_,hx⟩ => hx)

include h hi

theorem duo_three_prices (A : C.ShortDuo (X.entry i) e f g r s)
    (hn : ¬ C.IndependentList (X.entry i)) :
    X.ThreePrices i 98 (195/2) 80 := by
  intro K P Z
  exact ⟨X.duo_best h hi K P Z A hn,X.tail_from_net K P _ _
    (X.duo_net_reduced h hi K P Z _ A hn (fun _ _ _ _ _ => id)),
    X.shared_partial K P _ _ (X.duo_released h K P _ _ A hn) le_rfl⟩

theorem duo_price_cases (A : C.ShortDuo (X.entry i) e f g r s)
    (hn : ¬ C.IndependentList (X.entry i)) :
    X.ThreePrices i (187/2) (187/2) 80 ∨
      i ∈ X.crossedSites ∧ (X.ThreePrices i (383/4) (383/4) 80 ∨
        i ∈ X.costlyDuos ∧ X.ThreePrices i 98 (195/2) 80) := by
  by_cases hx : i ∈ X.crossedSites
  case neg =>
    exact .inl (X.shared_three (fun K P L => X.duo_sparse h hi K P L A hn
      (fun H => hx (mem_filter.mpr ⟨mem_univ _,H⟩))) (fun K P _ => X.duo_released h K P _ _ A hn))
  refine .inr ⟨hx,?_⟩
  by_cases hh : i ∈ X.costlyDuos
  · exact .inr ⟨hh,X.duo_three_prices h hi A hn⟩
  exact .inl (X.shared_three (fun K P L => X.duo_reduced h hi K P L A hn
    (fun H => hh (mem_filter.mpr ⟨mem_univ _,H⟩))) (fun K P _ => X.duo_released h K P _ _ A hn))

end RegularIndex
end
end Tuza.ColorPlan
