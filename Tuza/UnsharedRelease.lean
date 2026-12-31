import Tuza.UnsharedRibRevision
import Tuza.BaseTotal

/-! # Synchronized purchases when the released bases are bought once -/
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

variable (M : Contract C)
variable {v : CoinSet F} {w : JointDraw V} {s : Draw (ContactIndex V)} {z : ℝ}

open Credits (bit halfPow)
variable (L' : C.KLabels X.shortMembers) (N : ShortGrouping X.shortMembers L'.red L'.spoke)
    {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)} (Q : X.Orders)

include h
theorem u_release_short (H : X.GiantLong i f) :
    ∃ Y : SplitPurchase V, Tuza.Requests.bill Y = 29 ∧
      ∀ coin σ c s T e k, C.Incidence (X.entry i) T e k → ¬ K.secured coin σ c T →
        Disjoint T (Y coin s c) → (∃ a ∈ releasedEdges C, a ∈ T) ∨
          ∃ l, C.Incidence (X.entry i) T f l := by
  obtain ⟨g,m,r,a,j',p,b,d,t,A,J,ho,hp,hl⟩ := H
  let Y : SplitPurchase V := Tuza.Requests.buy (fun _ _ => act g a) g
  refine ⟨Y,?_,?_⟩
  · rw [show Tuza.Requests.bill Y = 116 * mass (act g a) from
      (bill_buy _ _).trans (charge_always (act g a)),Tuza.Requests.activation A.triangle]
    norm_num
  intro coin σ c s T e k I hn ha
  by_cases hef : e = f
  · exact .inr ⟨_,hef ▸ I⟩
  rcases hl e I.2.2.1 hef T I.full with rfl|rfl
  · have hA := BlockKit.unpaid_act hn (C.single_edge_blue h.feasible A.single A.second)
      (C.nonbase_blue A.ordinary.nonbase)
    exact False.elim (disjoint_left.mp ha (by simp : g ∈ _) (mem_buy hA))
  exact .inl (released_hit J.member)

theorem u_released (hu : i ∈ X.uSites) :
    X.SharedClaim K P D L (releasedEdges C) i 87 := by
  obtain ⟨_,f,H⟩ := mem_filter.mp hu
  obtain ⟨Y,hq,hY⟩ := X.u_release_short h K H
  obtain ⟨_,_,_,_,_,_,_,_,_,A,_⟩ := H
  let Z := Tuza.Requests.long (ContactIndex V) f
  have hz : Tuza.Requests.bill Z = 58 :=
    long_edge_bill _ (h.feasible.occupied_edges (IsFeasible.single_sub A.single A.first))
  apply X.shared_partial K P D L _ le_rfl
  refine ⟨X.noRequests,fun _ b s c => Z b s c ∪ Y b s c,?_,?_⟩
  · have hh := (Rat.cast_le (K := ℝ)).mpr ((bill_union Z Y).trans (add_le_add hz.le hq.le))
    rw [X.no_orders,Fintype.expect_const]
    push_cast at hh ⊢
    linarith only [hh]
  intro w b σ c s T a k I hd hu hh hn
  obtain ⟨l,J⟩ := (hY b σ c s T a k I hu (hh.mono_right subset_union_right)).resolve_left hn
  exact False.elim (disjoint_left.mp hh J.demand_mem (mem_union_left _ (mem_buy (J.unpaid hu).1)))

end
end Tuza.ColorPlan.RegularIndex
