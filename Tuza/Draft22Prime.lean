import Tuza.Draft19Regular
import Tuza.Draft22Clients

/-! # §§18, 19, 22. Actual D′ customers and one register
This case permits arbitrary multiplicities of registered prime users
at a released book. The ordinary neighbors of unmatched clients have
only a tails permission at that contact. -/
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

variable (L : C.KLabels X.shortMembers)

variable (D' : ∀ j : late X, Draft19.Client C (X.entry j))


include h hi in
theorem prime_joint (hn : X.mainGroup = ∅) (hs : partners X D') (hp : noLongM X D') :
    Joint X K P L (fun i T => splitRule (X.splitSide i) T) 21 5 := by
  let B := clients X D'
  obtain ⟨Z,z,hz,ha,hb⟩ := B.alone h hi X
  obtain ⟨R,Y,u,hu,hr,hy⟩ := unpaired_orders X h hi K P D'
  refine ⟨fun _ s => C.tallyWeight z + C.tallyWeight (u s) + X.totalOrders P R,?_,?_⟩
  · rw [Fintype.expect_const,expect_add_distrib,expect_add_distrib,
      Fintype.expect_const,Fintype.expect_const]
    rw [Fintype.card_coe] at ha
    change _ ≤ 12 * (B.singlesLeft.card : ℝ) at hr
    linarith only [ha,hr,Nat.cast_nonneg (α := ℝ) (team X).card]
  intro w s
  refine ⟨fun i => TicketSite.nil C (X.entry_single i),fun _ _ _ => ∅,
    fun b σ c => Z b σ c ∪ Y s b σ c,fun b σ c => z b σ c + u s b σ c,X.noRequests,R,?_,?_,?_,empty_honor X K hn,?_⟩
  · simp only [empty_union]
    exact (hz.union (hu s)).relax (by decide) (by linarith)
  · rw [tally_add,X.no_orders,add_zero]
  · intro b σ c S hm
    exact (notMem_empty S (hn ▸ hm)).elim
  intro b σ c j hj T e k I hd hm hdis
  obtain ⟨hZ,hY⟩ := disjoint_union_right.mp hdis
  let v : late X := ⟨j,hj⟩
  have hv : C.Incidence (B.single v) T e k := I
  obtain ⟨hv',he⟩ := hb K b σ c v T e k hv hm hZ
  have ht : T = (D' v).request := he
  rcases hy v hv' s b σ c (ht ▸ hm) (ht ▸ hY) with hx|⟨rfl,hx⟩
  · rw [ht]
    exact .inr hx
  obtain ⟨i,hne,f,r,J⟩ := plain_request X h L D' hn hs hp hv' I ht hd (ht ▸ hx)
  have hq : C.Incidence (B.single i) T f r := J
  have hJ := (hb K true σ c i T f r hq hm hZ).2
  exact (unpaired B hv' hne (hJ.symm.trans he)).elim

include h hi in
theorem prime_clients [Nonempty V] (hn : X.mainGroup = ∅) (hs : partners X D') (hp : noLongM X D') :
    ∃ A : X.Balanced K P, Cut.IntegerBill 21 (11 * packingNumber G)
      (fun x => A.rule.count true (Cut.color x)) := by
  obtain ⟨L⟩ := labels X
  have ht := shared X h hi K P L _ (enough X _) (prime_joint X h hi K P L D' hn hs hp)
  norm_num at ht
  exact ht

end Draft14
end
end Tuza.ColorPlan.RegularIndex
