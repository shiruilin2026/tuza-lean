import Tuza.Direct15Route

/-! # Section 15. A U payment on an arbitrary surrounding sheet
The local site is fixed before the priority draw. A reciprocal switch may
replace the common short demand, but cannot remove the long demand or the
short red used for an exterior long base. -/
namespace Tuza.ColorPlan.RegularIndex.Direct15
open Finset Sym2 FullCut Tuza.Requests Tuza.Tickets
open Tuza.Credits (bit)
open Tuza.Credits.Priority
open scoped BigOperators Classical
noncomputable section
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {i : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {D : Finset (Edges V)} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (prepaid : Finset (Edges V))
    (X : C.RegularIndex) (P : X.Plans)
    (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z)
    (A : C.Giant S f e m a r i) (U : C.SideBase S f p q d l) (hl : l ∉ extended G F)


section Short
variable (B : C.Giant S f g m a r i) (H : C.SideBase S f p b d t)
    (ho : t ∉ extended G F) (hp : p = g ∨ p = m ∧ t = r)

include h B H ho hp in
theorem source (hl : ∀ e ∈ S, e ≠ f → ∀ T ∈ C.fullTriangles e, T = {g,a,r} ∨ T = {p,b,t}) :
    ∃ P, Tuza.ColorPlan.Short18.{v,j} C S f P (NamedSpoke.pay18 C g a r p b)
      (NamedSpoke.tally18 C g a r p b) (73/2) ∧ ∀ j, (P.request j).demand ≠ f := by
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
  refine ⟨P,⟨(NamedSpoke.local18 C g a r p b).relax (by decide) le_rfl,?_,
    fun j => (hall j).role,hlocal,?_⟩,
    fun j => (hall j).demand ▸ H.other⟩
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

end Short

open Draft14 (Coin)

variable {o : Fin (singleCount F)} (inbox : Finset (Edges V))

structure ReceiptU (L : C.KLabels D) (M : ShortGrouping D L.red L.spoke)
    (X : C.RegularIndex) (P : X.Plans) (o : Fin (singleCount F)) (f : Sym2 V)
    (inbox : Finset (Edges V)) where
  site : C.TicketSite (X.entry o)
  roles : ∀ j, (site.request j).role = .both
  short : ∀ j, (site.request j).demand ≠ f
  orders : X.Orders
  buy : Order V → C.MarkBuy
  tally : Order V → C.MarkTally
  bound : ∀ π, C.MarkBound (buy π) (tally π) 16 2
  cost : (𝔼 π, C.tallyWeight (tally π)) + X.totalOrders P orders +
    (site.fee : ℝ) + debitK L M X o f inbox ≤ 86 + transfer inbox
  own : ∀ π σ c, ∀ e ∈ buy π true σ c, e ∈ X.entry o ∨ e ∉ extended G F
  rule : ∀ π (Z : C.MarkBuy), (∀ σ c, buy π true σ c ⊆ Z true σ c) →
    ∀ j, (site.request j).local18 Z
  cover : ∀ {J : Type j} [Fintype J] (A : C.TicketSheet J) (R : A.Reserve),
    A.Separate → (∀ j, ∃ k, A.row k = site.request j) →
    (∀ k, (A.row k).role = .both → (A.row k).demand ∈ X.entry o →
      ∃ j, A.row k = site.request j) →
    ∀ (K : C.BlockKit) π b σ c (Z : C.MarkBuy), buy π b σ c ⊆ Z b σ c →
      ∀ T e k, C.Incidence (X.entry o) T e k → ¬K.secured b σ c T →
        A.Duty18 R Z b σ c T ∨
          b = true ∧ inbox = ∅ ∧ e = f ∧ outU L M X o f orders π T

include h hi hd in
theorem long_payment
    (A : C.Giant (X.entry o) f e m a r i)
    (U : C.SideBase (X.entry o) f p q d l) (hl : l ∉ extended G F) :
    ∃ (Q : X.Orders) (Z : Order V → (V → Bool) → Edges V),
      (∀ π, Cut.Reads 16 (Z π)) ∧
      (∀ π c, Z π c ⊆ {f}) ∧
      (𝔼 π, C.tallyWeight (bothCount C f Z π)) + X.totalOrders P Q +
        debitK L M X o f inbox ≤ 99/2 + transfer inbox ∧
      ∀ (K : C.BlockKit) π σ c T k, C.Incidence (X.entry o) T f k →
        ¬K.secured true σ c T → f ∉ Z π c →
        (r ∈ T ∧ r ∈ NamedSpoke.direct18 e a r p q c) ∨
          (inbox = ∅ ∧ outU L M X o f Q π T) := by
  have he := triangle_subset_edges G ((h.feasible.valid _ A.single).subset
    (mem_singleton_self _)) A.first
  by_cases hu : inbox.Nonempty
  · refine ⟨X.noRequests,fun _ => crossingPay f,?_,?_,?_,?_⟩
    · intro π
      exact ((Cut.Reads.same f).by_one _ fun _ _ ha =>
        by simp only [crossingPay,ha]).mono (by decide)
    · intro π c
      dsimp only [crossingPay]
      split <;> simp
    · rw [bothCost he,X.no_orders P]
      norm_num [crossing_mean he,debitK,preK,hu,transfer]
    intro K π σ c T k I hn hf
    exact False.elim (hf (by simp [crossingPay,(I.unpaid hn).1]))
  obtain ⟨Z,hZ,hsub,hrow,hslot,hbill⟩ := heads h hi L M ∅ X P hd A U hl
  refine ⟨X.headOrders (X.entry o) f (X.outerNeighbors (X.entry o) f) h.feasible,Z,hZ,hsub,?_,?_⟩
  · rw [bothCost he,transfer,ite_eq_right hu,add_zero,debitK,preK,ite_eq_right hu]
    exact hbill
  intro K π σ c T k I hn hf
  rcases (I.at_outer h.feasible hn).1 with hb|hb
  · exact .inr ⟨not_nonempty_iff_eq_empty.mp hu,
      outgoing h hi L M X A U hl K hn (I.basic hb) fun W hw g t J hg ha =>
        hf (hslot W hw g t J π c hg ha)⟩
  exact .inl (hrow K π σ c _ k I hb hn hf)

include h hi hd in
/-- Section 15, U. With an incoming transfer the long side buys every
crossing. Otherwise the order and K expenses are included in 86. -/
theorem receiptU (H : X.GiantLong o f) :
    Nonempty (ReceiptU.{v,j} L M X P o f inbox) := by
  obtain ⟨e,m,r,a,i,p,q,d,l,A,U,hl,hp,hlist⟩ := H
  obtain ⟨N,hshort,hother⟩ := source.{v,j} h A U hl hp hlist
  obtain ⟨Q,Z,hZ,hsub,hc,hcover⟩ := long_payment h hi L M X P hd inbox A U hl
  let Y := NamedSpoke.pay18 C e a r p q
  let y := NamedSpoke.tally18 C e a r p q
  let W := bothBuy C f Z
  let w := bothCount C f Z
  refine ⟨⟨N,hshort.both,hother,Q,fun π b σ c => Y b σ c ∪ W π b σ c,
    fun π b σ c => y b σ c + w π b σ c,?_,?_,?_,?_,?_⟩⟩
  · intro π
    have hb : C.MarkBound (W π) (w π) 16 1 :=
      MarkBound.exact_size (fun _ => (hZ π).map Finset.card)
    exact (hshort.count.union hb).relax (by decide) (by norm_num)
  · simp only [C.tally_add,expect_add_distrib,Fintype.expect_const]
    unfold w y
    linarith only [hc,hshort.price]
  · intro π σ c g hg
    rcases mem_union.mp hg with hg|hg
    · simp only [Y,NamedSpoke.pay18,NamedSpoke.direct18] at hg
      split at hg
      · rw [mem_singleton] at hg
        split at hg
        · exact .inl (hg.symm ▸ A.second)
        exact .inr (hg.symm ▸ A.outer)
      contradiction
    exact .inl ((mem_singleton.mp (hsub π c hg)).symm ▸ A.first)
  · intro π R hR
    exact hshort.rule R fun σ c => subset_trans subset_union_left (hR σ c)
  intro J _ B R hs hN ho K π coin σ c V' hv T g k I hn
  by_cases hgf : g = f
  case neg =>
    exact .inl (hshort.duty B R hs hN V' K coin σ c (subset_trans subset_union_left hv)
      T g k I hn hgf)
  subst g
  cases coin
  · refine .inl (.inl (not_disjoint_iff.mpr ⟨_,I.demand_mem,hv (mem_union_right _ ?_)⟩))
    simp [W,bothBuy,crossingPay,(I.unpaid hn).1]
  by_cases hbuy : f ∈ Z π c
  · refine .inl (.inl ⟨_,I.demand_mem,hv (mem_union_right _ hbuy),?_⟩)
    intro j hj hd
    obtain ⟨k,hk⟩ := ho j hj.1 (by rw [hd]; exact A.first)
    rw [hk] at hd
    exact (hother k hd).elim
  rcases hcover K π σ c T k I hn hbuy with ⟨hr,hy⟩|⟨hem,hout⟩
  · exact .inl (TicketSheet.Duty18.red A.outer hr (hv (mem_union_left _ hy)))
  exact .inr ⟨rfl,hem,rfl,hout⟩
end
end Tuza.ColorPlan.RegularIndex.Direct15
