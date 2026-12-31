import Tuza.Direct19Sheet
import Tuza.LocalRestricted

/-! ## §19. The actual two users at a discounted short designation -/
namespace Tuza.ColorPlan.Draft19.Batch
open Finset Sym2 FullCut RegularIndex
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {B : Batch C J} {h : IsOptimal (triangles G) F}
    {E : Finset (Edges V)} {P : ∀ i : E, C.TicketSite i.val}
    {T S : Edges V} {p q r : Sym2 V}

open Tickets Tuza.Requests
structure Link (C : ColorPlan G F) where
  source : Edges V
  dest : Edges V
  demand : Sym2 V
  other : Sym2 V
  red : Sym2 V
  joined : C.PriorityJoin source dest demand other red

def Link.contact (Z : Link C) : Edges V := {Z.demand,Z.other,Z.red}

omit [Fintype J] in
theorem link_exists (B : Batch C J) (h : IsOptimal (triangles G) F) (j : J)
    (hp : SinglePartner F (B.single j) (B.request j)) :
    ∃ Z : Link C, Z.source = B.single j ∧ Z.contact = B.request j := by
  obtain ⟨W,hW,hn,hm⟩ := hp
  obtain ⟨ht,f,_,r,ho,he⟩ := C.mem_basicTriangles.mp (B.row j).basic
  change B.request j = _ at he
  change B.request j ∈ triangles G at ht
  rw [he] at hm ht
  obtain ⟨q,hq,hw⟩ := not_disjoint_iff.mp hm
  rw [mem_insert,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl
  · exact (hn (singleton_injective (h.feasible.owner hW (B.row j).single
      (by simpa using hw) (by simpa using (B.row j).second)))).elim
  · exact ⟨⟨_,_,_,_,_,⟨(B.row j).single,hW,(B.row j).second,hw,ho,ht⟩⟩,rfl,he.symm⟩
  exact (ho (mem_union_left _ (IsFeasible.single_sub hW hw))).elim

theorem oriented {N : C.Nomination} {Z : Link C}
    (hv : IsFeasible (triangles G) F) (hs : Z.source ≠ Z.dest)
    (he : N.demand ∈ Z.source) {q : Sym2 V} (ht : q ∈ Z.contact) (hq : q ∈ N.contact) :
    ∃ y, C.ShortMixed N.b N.x N.a y Z.demand Z.other Z.red := by
  have P := Z.joined
  have A : C.CommonContact Z.source Z.dest Z.demand Z.other Z.red :=
    ⟨P.left,P.right,hs,P.first,P.second,.inl P.outer,P.contact⟩
  apply N.use.short_mixed hv A he P.outer
  rw [Link.contact,mem_insert,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact .inl (N.own_demand hv P.left P.first hq)
  · exact (hs (N.owner hv P.left he P.right P.second hq)).elim
  rw [Nomination.contact,book_sides,mem_insert,mem_insert,mem_singleton] at hq
  rcases hq with hh|hh|hh
  · exact (P.outer (mem_union_left _ (hh.symm ▸
      in_old_support (mem_sdiff.mp (N.use.base.blue hv)).1))).elim
  · exact (P.outer (mem_union_left _ (IsFeasible.single_sub P.left (hh.symm ▸ he)))).elim
  exact .inr hh

structure TwoUses (N L : C.Nomination) (Z : Link C) where
  y : V
  side : Bool
  mixed : C.ShortMixed N.b N.x N.a y Z.demand Z.other Z.red
  light : Light C N.b N.x L.a side
  diff : L.a ≠ N.a
  triangle : L.contact = tri N.b N.x L.a
  activated : ∀ c, L.active c → lightOn N.b N.x L.a side c

namespace Link
variable (A : C.TicketSheet J) (h : IsOptimal (triangles G) F)

include h
omit [Fintype J] in
theorem twin {Z : Link C} (i k : J) (hn : i ≠ k)
    (he : (A.row k).book = (A.row i).book)
    (hm : ∃ y, C.ShortMixed (A.row i).b (A.row i).x (A.row i).a y Z.demand Z.other Z.red) :
    Nonempty (TwoUses (A.row i) (A.row k) Z) := by
  have hd : (A.row k).a ≠ (A.row i).a :=
    fun ha => hn (A.at_pair k h.feasible he ha).symm
  have hb : (A.row k).base = (A.row i).base := by rw [A.label _ h.feasible,he,A.label _ h.feasible]
  have hx := (A.row k).use
  obtain ⟨y,hy⟩ := hm
  rcases Sym2.eq_iff.mp hb with ⟨hb,hx'⟩|⟨hb,hx'⟩
  · rw [hb,hx'] at hx
    refine ⟨y,false,hy,hx,hd,by rw [Nomination.contact,hb,hx'],?_⟩
    intro c ha
    rw [Nomination.active,Nomination.demand,Nomination.base,hb,hx'] at ha
    exact ha
  rw [hb,hx'] at hx
  refine ⟨y,true,hy,hx,hd,by rw [Nomination.contact,hb,hx',tri_swap],?_⟩
  intro c ha
  rw [Nomination.active,Nomination.demand,Nomination.base,hb,hx'] at ha
  exact ha


end Link
namespace Setup
variable (R : B.Setup h P) {j : J} {Z : Link C}

structure Discount (R : B.Setup h P) (j : J) (Z : Link C) where
  outer : j ∈ B.exposed
  site : E
  slot : (P site).contacts
  light : ((P site).request slot).role = .light
  same : ((P site).request slot).book = (R.A.row (.inl ⟨j,outer⟩)).book
  pair : TwoUses (R.A.row (.inl ⟨j,outer⟩)) ((P site).request slot) Z

theorem discount (hpay : R.tariff j = 43/4)
    (hs : Z.source = B.single j) (ht : Z.contact = B.request j) :
    Nonempty (R.Discount j Z) := by
  have he : j ∈ B.exposed := by
    by_contra ha
    rw [tariff,dite_eq_right ha] at hpay
    norm_num at hpay
  let i : B.exposed := ⟨j,he⟩
  have hr : R.A.restricted18 (R.A.row (.inl i)).book := by
    by_contra ha
    rw [tariff,dite_eq_left he,TicketSheet.tariff18,ite_eq_right ha] at hpay
    norm_num at hpay
  have hp : (R.A.row (.inl i)).role = .prime := by
    rw [R.first,(B.use_spec h i).2.2.1]
  obtain ⟨k,hk,hl,hb,_⟩ := R.A.sole_light h _ hp hr.2.2.2.2
  have hm : ∃ y, C.ShortMixed (R.A.row (.inl i)).b (R.A.row (.inl i)).x
      (R.A.row (.inl i)).a y Z.demand Z.other Z.red := by
    obtain ⟨_,u,hu,hw⟩ := B.registered j (mem_filter.mp he).2
    have ha := B.use_spec h i
    apply oriented (Z := Z) (q := u) h.feasible (Z.joined.common h.feasible).ne
    · rw [R.first,hs]; exact ha.2.1
    · rw [ht]; exact hu
    rw [R.first,ha.1]; exact hw
  have H := Link.twin R.A (Z := Z) (h := h) _ _ hk hb hm
  rcases k with k|⟨m,n⟩
  · rw [R.first,(B.use_spec h k).2.2.1] at hl
    contradiction
  rw [R.other] at hl hb H
  exact ⟨⟨he,m,n,hl,hb,Classical.choice H⟩⟩


namespace Withheld
variable {R} (A : R.Withheld) (Z : A.senders → Link C)
    (hs : ∀ i, (Z i).source = B.single i)
    (ht : ∀ i, (Z i).contact = B.request i)

def partner (i : A.senders) :=
  Classical.choice (R.discount (A.price i) (hs i) (ht i))

def user (i : A.senders) : B.Index P := .inr ⟨(A.partner Z hs ht i).site,(A.partner Z hs ht i).slot⟩
theorem light (i : A.senders) :
    (R.A.row (A.user Z hs ht i)).role = .light ∧ (R.A.row (A.user Z hs ht i)).book = A.book i := by
  rw [user,R.other]
  exact ⟨(A.partner Z hs ht i).light,(A.partner Z hs ht i).same⟩

theorem only (i : A.senders) (k : B.Index P) (hk : (R.A.row k).book = A.book i) :
    k = A.sender i ∨ k = A.user Z hs ht i := by
  obtain ⟨hp,hz,hb,hh,hl⟩ := A.paid i
  have hm := R.A.member k
  rw [hk] at hm
  cases he : (R.A.row k).role <;> rw [he] at hm
  case prime =>
    left
    apply R.A.at_pair k h.feasible hk
    exact card_le_one.mp hp.le _ hm _
      ((R.A.belongs _).mpr ⟨_,rfl,A.prime i,rfl⟩)
  case light =>
    right
    apply R.A.at_pair k h.feasible (hk.trans (A.light Z hs ht i).2.symm)
    exact card_le_one.mp hl.le _ hm _
      ((R.A.belongs _).mpr ⟨_,(A.light Z hs ht i).2,(A.light Z hs ht i).1,rfl⟩)
  case both => exact (notMem_empty _ (card_eq_zero.mp hb ▸ hm)).elim
  case heads => exact (notMem_empty _ (card_eq_zero.mp hh ▸ hm)).elim
  case late => exact (notMem_empty _ (hz ▸ hm)).elim


end Withheld
end Setup
end
end Tuza.ColorPlan.Draft19.Batch
