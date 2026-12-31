import Tuza.Draft20Fixed
import Tuza.Draft20Partition

/-! # The §20 price in the common sum

The membership proof for the main group places each member in the
86-unit portion of the budget. The main group's local purchase includes
the single allowance for released bases and the listed outside tickets.
-/
namespace Tuza.ColorPlan.RegularIndex.Draft14
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans)

include h hi

theorem team_sub : team X ⊆ X.unsettled :=
  fun i hm => main_free X h hi i ((in_team X).mp hm)

theorem team_count : (early X).card + (team X).card + (late X).card = X.unsettled.card := by
  have hd : Disjoint (early X) (late X) := by
    intro S he hl i hm
    exact ((mem_sdiff.mp (mem_sdiff.mp (hl hm)).1).2 (mem_sdiff.mp (he hm)).1).elim
  have hu : early X ∪ late X = X.unsettled \ team X := by
    ext i
    simp only [early,late,rest,mem_union,mem_sdiff]
    have : i ∈ family X → i ∈ X.unsettled := fun hm => subset X hm
    tauto
  have hc := card_sdiff_add_card_eq_card (team_sub X h hi)
  rw [←hu,card_union_of_disjoint hd] at hc
  omega

theorem sum_budget :
    (∑ i ∈ X.further \ X.unsettled, X.share22 i) + 86 * (early X).card +
      86 * (team X).card + 86 * (late X).card = ∑ i ∈ X.further, X.share22 i := by
  have hh (i) (hm : i ∈ X.unsettled) : X.share22 i = 86 := by
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hm
    simp [share22,extra22,ha,hb]
  have hs := sum_sdiff (f := X.share22) (unpaid X)
  rw [sum_congr (s₁ := X.unsettled) rfl hh,sum_const,nsmul_eq_mul,
    ←team_count X h hi,Nat.cast_add,Nat.cast_add] at hs
  linarith only [hs]

theorem team_local [Nonempty V] (L : C.KLabels X.shortMembers)
    (R : ∀ i, C.TicketSite (X.entry i)) (H : X.Flat (late X) R) :
    X.LocalCarePages P K X.mainGroup (X.allRule L) (X.claimList (late X) R)
      (86 * (team X).card + 14 * C.release.card + ∑ i ∈ late X, ((R i).fee : ℝ))
      19 (3 * packingNumber G) := by
  have ho : ∀ i ∈ late X, X.entry i ∉ C.scarceSites := by
    intro i hm hs
    exact (mem_filter.mp (late_out X hm)).2 (mem_union_right _ (mem_union_left _ hs))
  obtain ⟨q,hq,Hq⟩ := X.main_care_local h hi P K (late X) R H ho L
  refine ⟨q,?_,?_⟩
  · rw [team_size,X.main_card,Nat.cast_add,Nat.cast_add]
    linarith only [hq,Nat.cast_nonneg (α := ℝ) X.fanMembers.card]
  have hmain : X.mainGroup.card ≤ packingNumber G := by
    rw [← team_size]
    have hu := card_le_univ (team X)
    rw [Fintype.card_fin] at hu
    exact hu.trans ((show singleCount F ≤ F.card from Nat.sub_le _ _).trans
      (h.feasible.card_le_nu (triangles_triple G)))
  rw [X.main_card] at hmain
  intro w
  obtain ⟨A,Q,u,hu,hc,ha,hb⟩ := Hq w
  refine ⟨A,Q,u,hu.relax le_rfl ?_,hc,ha,hb⟩
  exact_mod_cast (show X.fanMembers.card + (packingNumber G + 2 * X.shortMembers.card) ≤
    3 * packingNumber G by omega)

end
end Tuza.ColorPlan.RegularIndex.Draft14
