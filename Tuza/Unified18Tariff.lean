import Tuza.Unified18Labels

/-! # Isolating the sole light-user exception to the full tariff -/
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

theorem full_tariff (i k : J) (hi : i ≠ k)
    (he : (E.row h i).book = (E.row h k).book) :
    A.unpairedRate (B.loc ι i) = 12 := by
  have hu (j) : (A.row (B.loc ι j)).role = .prime := by rw [S.prime,E.row_prime]
  have h₁ := A.member (B.loc ι i)
  have h₂ := A.member (B.loc ι k)
  have hb : (A.row (B.loc ι i)).book = (A.row (B.loc ι k)).book := by
    rw [S.prime,S.prime,he]
  rw [hu] at h₁
  rw [hu,← hb] at h₂
  have hn : (A.rangeAt (A.row (B.loc ι i)).book .prime).card ≠ 1 := by
    intro hh
    exact hi (B.loc_inj (A.at_pair _ h.feasible hb (card_le_one.mp hh.le _ h₁ _ h₂)))
  simp [TicketSheet.unpairedRate,hn]

theorem restricted_case (i : J) (hi : A.unpairedRate (B.loc ι i) ≠ 12) :
    (∀ k, (E.row h i).book = (E.row h k).book → i = k) ∧
    (A.rangeAt (E.row h i).book .heads).card = 0 ∧
    (A.rangeAt (E.row h i).book .light).card = 1 := by
  refine ⟨fun k he => by_contra fun hn => hi (S.full_tariff i k hn he),?_⟩
  unfold TicketSheet.unpairedRate Credits.singleAllowance at hi
  rw [S.prime] at hi
  dsimp only at hi
  split_ifs at hi with hp hq
  · exact hq.2
  · contradiction
  contradiction

end Schema
end WeakBatch

end
end Tuza.ColorPlan

