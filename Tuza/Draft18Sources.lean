import Tuza.Draft18Duties
import Tuza.UnsharedShort

/-! # Exporting the original section 15 and 17 rules for the comparison

A short rule supplies its site, direct bill, response to reciprocal
switches, and the two permitted ways to meet any non-long duty.
The long payment is kept separate, as it depends on incoming requests.
-/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open TicketSheet (Duty18)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {f g m a p b d t r k e l : Sym2 V} {i : PageGroup (Sym2 V)}
    {u v x z : V} (h : IsOptimal (triangles G) F)
    {J : Type*} [Fintype J]

/-- Short payments on an arbitrary surrounding sheet. The direct
price and the two-branch contributions to the bases are combined here.
No part of the 14 per released base is included. -/
structure Short18 (C : ColorPlan G F) (S : Edges V) (f : Sym2 V)
    (P : C.TicketSite S) (Y : C.MarkBuy) (y : C.MarkTally) (cost : ℝ) : Prop where
  count : C.MarkBound Y y 12 1
  price : C.tallyWeight y + P.fee ≤ cost
  both : ∀ j, (P.request j).role = .both
  rule : ∀ X : C.MarkBuy, (∀ σ c, Y true σ c ⊆ X true σ c) →
    ∀ j, (P.request j).local18 X
  duty : ∀ {J : Type*} [Fintype J] (A : C.TicketSheet J) (U : A.Reserve),
    A.Separate → (∀ j, ∃ k, A.row k = P.request j) →
      ∀ (X : C.MarkBuy) (K : C.BlockKit) coin σ c, Y coin σ c ⊆ X coin σ c →
        ∀ T e k, C.Incidence S T e k → ¬K.secured coin σ c T → e ≠ f →
          A.Duty18 U X coin σ c T

namespace Giant
variable (B : C.Giant S f g m a r i) (H : C.SideBase S f p b d t)
    (ho : t ∉ extended G F) (hp : p = g ∨ p = m ∧ t = r)

include h B H ho hp in
theorem short18 (hl : ∀ e ∈ S, e ≠ f → ∀ T ∈ C.fullTriangles e, T = {g,a,r} ∨ T = {p,b,t}) :
    ∃ P Y y, C.Short18 S f P Y y (73/2) := by
  have hs : ∀ T, C.BasicSpoke g T → T = {g,a,r} := by
    rintro T ⟨hT,q,s,hq,hs,rfl⟩
    obtain rfl := B.unique s ⟨hs,q,hq.nonbase,hT⟩
    exact contact_of_same_red hT B.triangle rfl rfl
  have hf : g ≠ p → ¬ C.HasBasicSpoke p := by
    intro hg
    obtain ⟨rfl,_⟩ := hp.resolve_left (Ne.symm hg)
    rintro ⟨T,hT,q,s,hq,hs,rfl⟩
    exact B.empty s ⟨hs,q,hq.nonbase,hT⟩
  have he : g = p ∨ r = t := hp.imp Eq.symm (fun h => h.2.symm)
  obtain ⟨P,hw,hall,⟨j,hj⟩,hlocal⟩ := B.named_short.site18 h B.single B.second H.edge
    (H.exterior ho) H.triangle he hs hf
  refine ⟨P,_,_,⟨(NamedSpoke.local18 C g a r p b).relax (by decide) le_rfl,?_,
    fun j => (hall j).role,hlocal,?_⟩⟩
  · rw [B.named_short.price18,hw]
    norm_num
  intro J _ A U hd hr X K coin σ c hx T e k I hn hen
  obtain ⟨k',hk⟩ := hr j
  rw [← hk] at hj
  have hh := B.named_short.duties18 h hd hj he hx U
  rcases hl e I.2.2.1 hen T I.full with rfl|rfl
  · exact hh.1 (BlockKit.unpaid_act hn (C.single_edge_blue h.feasible B.single B.second)
      B.ordinary.blue)
  exact hh.2 (BlockKit.unpaid_act hn (C.single_edge_blue h.feasible B.single H.edge)
    (H.call.blue h.feasible))

end Giant

namespace ThirdSpoke

variable (B : C.ThirdSpoke u v x z d)
    (H : C.SideBase (tri u v x) s(u,v) s(v,x) p l t)
    (ho : t ∉ extended G F)

include h B H ho in
theorem source18 (hl : ∀ e ∈ tri u v x, e ≠ s(u,v) → ∀ T ∈ C.fullTriangles e,
    T = {s(v,x),s(v,z),s(x,z)} ∨ T = {s(u,x),s(u,z),s(x,z)} ∨ T = {s(v,x),p,t}) :
    ∃ P Y y, C.Short18 (tri u v x) s(u,v) P Y y (205/4) := by
  obtain ⟨P,L⟩ := B.site18 h H ho
  refine ⟨P,_,_,⟨local18 C u v x z p,?_,L.conditional,L.applies,?_⟩⟩
  · have hc := B.comparison18 h H L (net := 51/4) le_rfl
    change C.tallyWeight _ + (charge18 P : ℝ) ≤ _
    linarith only [hc]
  intro J _ A U hd hr X K coin σ c hx T e k I hn hen
  have hh := B.duties18 h L hd hr hx U
  rcases hl e I.2.2.1 hen T I.full with rfl|rfl|rfl
  · exact hh.1 (BlockKit.unpaid_act hn (C.single_edge_blue h.feasible B.lengths.single
      B.lengths.second) B.spoke.blue)
  · exact hh.2.1 (BlockKit.unpaid_act hn (C.single_edge_blue h.feasible B.lengths.single
      B.lengths.last) (B.third.call.blue h.feasible))
  exact hh.2.2 (BlockKit.unpaid_act hn (C.single_edge_blue h.feasible B.lengths.single H.edge)
    (H.call.blue h.feasible))

end ThirdSpoke
end
end Tuza.ColorPlan
