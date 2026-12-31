import Tuza.UnsharedHeads
import Tuza.UnsharedThird
import Tuza.MultipleResolution

/-! # Receipts valid on both the shared and the unshared third-demand lists -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R U W Z : Edges V} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets

namespace Giant
variable (A : C.Giant S f g m a r i) (J : C.SideBase S f p b d t)
    (ho : t ∉ extended G F) (K : C.BlockKit)
include A h J ho

theorem giant_offer {q : ℚ}
    (hq : q + 27/2 * (C.exteriorBases f).card ≤ 49/2) (hh : K.HomeCost S (77/2))
    (hs : ∃ P : C.TicketSite S, P.DuoRoles ∧ P.fee = 5 ∧
      ∀ σ c, ¬K.secured true σ c {p,b,t} → ¬act g a c → P.Due {p,b,t} true c)
    (hl : ∀ e ∈ S, e ≠ f → ∀ T ∈ C.fullTriangles e, T = {g,a,r} ∨ T = {p,b,t}) :
    K.DuoPlan S (RegularIndex.headSet (C.basicTriangles f)) q := by
  obtain ⟨R,hr,hfee,hd⟩ := hs
  obtain ⟨Z,hZ,hcost,hf,hg⟩ := A.long_and_short h J ho K
  refine BlockKit.DuoPlan.make hh R hr Z hZ ?_ (by linarith only [hfee,hcost,hq])
  intro σ c T e k I _ hn hD
  by_cases he : e = f
  · subst e
    rcases (I.at_outer h.feasible hn).1 with h₁|h₂
    · exact .inr ⟨rfl,I.basic h₁⟩
    exact False.elim (hf σ c _ _ I h₂ hn hD)
  rcases hl e I.2.2.1 he T I.full with rfl|rfl
  · have ha := BlockKit.unpaid_act hn (C.single_edge_blue h.feasible A.single A.second)
      (C.nonbase_blue A.ordinary.nonbase)
    exact False.elim ((hg c ha).1 hD)
  have hb := BlockKit.unpaid_act hn (C.single_edge_blue h.feasible A.single J.edge)
    (J.call.blue h.feasible)
  exact .inl (hd σ c hn (fun ha => (hg c ha).2 hb hD))

end Giant
end
end Tuza.ColorPlan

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

variable {a b m d p : Sym2 V} {j' : PageGroup (Sym2 V)}

include h hi

theorem giant_heads (A : C.Giant (X.entry i) f g m a r j')
    (J : C.SideBase (X.entry i) f p b d t) (ho : t ∉ extended G F)
    (H : K.DuoPlan (X.entry i) (headSet (C.basicTriangles f))
      (X.headCost D L i (C.basicTriangles f))) : X.MarkPageBill K P D L i 86 := by
  have hc : X.AllowedHeads i (C.basicTriangles f) := by
    refine X.basic_guarded h rfl A.first ?_
    intro U e k W hk hd
    exact A.guard_addition h hi W hk hd J.edge J.other (J.exterior ho)
  exact X.finish_set K P D L rfl H (X.set_bill h hi K P D L
    (fun _ ht => ⟨A.single_partner h ht,f,A.first,ht⟩) hc)

theorem giant_bill (A : C.Giant (X.entry i) f g m a r j')
    (J : C.SideBase (X.entry i) f g b d t) (ho : t ∉ extended G F)
    (he : C.fullTriangles m = ∅)
    (hg : C.fullTriangles g = {{g,a,r},{g,b,t}})
    (hq : X.headCost D L i (C.basicTriangles f) + 27/2 * (C.exteriorBases f).card ≤ 49/2) :
    X.MarkPageBill K P D L i 86 := by
  refine X.giant_heads h hi K P D L A J ho (A.giant_offer h J ho K hq
    (A.short_home h J he hg K) (A.short_site h J ho K) ?_)
  intro e hu hne T ht
  rw [A.face,mem_insert,mem_insert,mem_singleton] at hu
  rcases hu.resolve_left hne with rfl|rfl
  · simpa only [hg,mem_insert,mem_singleton] using ht
  exact False.elim (notMem_empty _ (he ▸ ht))

theorem third_spoke_bill (A : C.ThirdGrowth (X.entry i) f g m r)
    (J : C.SideBase (X.entry i) f m b d r) (B : C.Primary g a r) (H : C.OrdinarySpoke a)
    (hg : C.fullTriangles g ⊆ C.basicTriangles g)
    (hq : X.headCost D L i (C.basicTriangles f) ≤ 49/2) : X.MarkPageBill K P D L i 86 := by
  obtain ⟨j',E⟩ := A.third_giant h J B H
  refine X.giant_heads h hi K P D L E J B.outer (E.giant_offer h J B.outer K ?_
    (A.third_short_home h J K B hg) (E.third_site h J K) ?_)
  · simpa [A.third_no_base h J E] using hq
  intro e hu hne T ht
  rcases (A.location h hu).resolve_left hne with rfl|rfl
  · exact .inl (A.short_basic B (hg ht))
  exact .inr (mem_singleton.mp ((A.singleton h J) ▸ ht))

end
end Tuza.ColorPlan.RegularIndex
