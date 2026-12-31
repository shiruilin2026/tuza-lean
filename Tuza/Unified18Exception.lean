import Tuza.Unified18Tariff

/-! # The remaining restricted D′ case for actual priority transfers -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut
namespace WeakBatch
variable {K : C.BlockKit} (B : WeakBatch K) (h : IsOptimal (triangles G) F)
    (E : C.PrimeBatch J) {ι : Type*} [Fintype ι] (N : ι → C.Nomination)

namespace Schema
variable {B h E N} {A : C.TicketSheet (B.Line J ι)} (S : B.Schema h E N A)

include S

theorem excess {I : Type*} [Fintype I] (Y : C.ScarceTable) (Z : I → C.Short19Request)
    (i : J) (j : I) (hu : (A.unpairedRate (B.loc ι i) : ℝ) < Y.debit19 Z j) :
    Y.rate (Z j).dest = .C4 ∧ (ScarceTable.labels19 Z (Z j).dest).card = 1 ∧
    (∀ k, (E.row h i).book = (E.row h k).book → i = k) ∧
    (A.rangeAt (E.row h i).book .heads).card = 0 ∧
    (A.rangeAt (E.row h i).book .light).card = 1 := by
  have hn : A.unpairedRate (B.loc ι i) ≠ 12 := by
    intro he
    rw [he,Rat.cast_ofNat] at hu
    exact (Y.debit_bounds Z j).2.not_gt hu
  have hh := (A.unpaired_bounds _).resolve_right hn
  rw [hh,Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat] at hu
  have hw : ¬ (Y.rate (Z j).dest = .C4 → 2 ≤ (ScarceTable.labels19 Z (Z j).dest).card) :=
    fun hq => (Y.reduced_debit Z j hq).not_gt hu
  have hr : Y.rate (Z j).dest = .C4 := by_contra fun hq => hw fun hq' => (hq hq').elim
  have hm : 0 < (ScarceTable.labels19 Z (Z j).dest).card :=
    card_pos.mpr ⟨_,mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩⟩
  have hc : ¬ 2 ≤ (ScarceTable.labels19 Z (Z j).dest).card := fun hh => hw fun _ => hh
  exact ⟨hr,by omega,S.restricted_case i hn⟩

end Schema
end WeakBatch

end
end Tuza.ColorPlan

