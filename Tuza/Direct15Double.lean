import Tuza.Direct15Cases
import Tuza.MultipleSpokeReceipt

/-! # Section 15. The complete U₂ payment
The two tests use the actual opposing edges and the actual costs of
regular orders and K. The two exterior tickets are heads-only. -/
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


variable {o : Fin (singleCount F)} (inbox : Finset (Edges V)) (allow : Allow V)

structure Receipt2 (L : C.KLabels D) (M : ShortGrouping D L.red L.spoke)
    (X : C.RegularIndex) (P : X.Plans) (o : Fin (singleCount F)) (f r : Sym2 V)
    (inbox : Finset (Edges V)) (allow : Allow V) where
  site : C.TicketSite (X.entry o)
  roles : site.DuoRoles
  orders : X.Orders
  buy : Draw2 V → C.MarkBuy
  tally : Draw2 V → C.MarkTally
  bound : ∀ z, C.MarkBound (buy z) (tally z) 12 1
  cost : (𝔼 z, C.tallyWeight (tally z)) + X.totalOrders P orders +
    (site.fee : ℝ) + (L.pay M ∅ (X.entry o) f : ℝ) ≤ 85
  own : ∀ z σ c, ∀ e ∈ buy z true σ c, e ∈ X.entry o ∨ e ∉ extended G F
  cover : ∀ (K : C.BlockKit) z b σ c T e k, C.Incidence (X.entry o) T e k →
    ¬K.secured b σ c T → Disjoint T (buy z b σ c) →
    site.Due T b c ∨ b = true ∧ e = f ∧ out2 L M X inbox allow o f r orders z T

def combine2 (C : ColorPlan G F) (Y : Draw2 V → (V → Bool) → Edges V)
    (Z : (V → Bool) → Edges V) (z : Draw2 V) : C.MarkBuy :=
  fun b _ c => if b then Y z c else Z c

def tally2 (C : ColorPlan G F) (Y : Draw2 V → (V → Bool) → Edges V)
    (Z : (V → Bool) → Edges V) (z : Draw2 V) : C.MarkTally :=
  fun b σ c => ((combine2 C Y Z z b σ c).card : ℝ)

theorem mean2 (Y : Draw2 V → (V → Bool) → Edges V) (Z : (V → Bool) → Edges V) :
    (𝔼 z, C.tallyWeight (tally2 C Y Z z)) =
      ((72 * (𝔼 z, 𝔼 c, ((Y z c).card : ℚ)) + 44 * (𝔼 c, ((Z c).card : ℚ)) : ℚ) : ℝ) := by
  have hh (z : Draw2 V) : C.tallyWeight (tally2 C Y Z z) =
      ((72 * (𝔼 c, ((Y z c).card : ℚ)) + 44 * (𝔼 c, ((Z c).card : ℚ)) : ℚ) : ℝ) := by
    unfold tally2
    rw [C.tally_exact]
    simp only [markBill,combine2,Bool.false_eq_true,↓reduceIte,Fintype.expect_const]
  simp only [hh,Rat.cast_add,expect_add_distrib,Fintype.expect_const]
  simp [Fintype.expect_eq_sum_div_card]
  rw [←mul_sum]
  ring

include h in
theorem double_spoke (A : C.MultipleLengths u v x)
    (B : C.Primary s(u,x) a r) (ha : C.OrdinarySpoke a) :
    ∃ i, C.ShortSpoke (tri u v x) s(v,x) s(u,x) a r i ∧
      C.Giant (tri u v x) s(v,x) s(u,x) s(u,v) a r i := by
  obtain ⟨hf,he,hn⟩ := A.arms h
  obtain ⟨i,hi,hs,ho⟩ := ha
  have H : C.ShortSpoke (tri u v x) s(v,x) s(u,x) a r i := by
    refine ⟨A.single,hf,he,hn.symm,hi,hs,ho,B.outer,B.triangle,?_⟩
    intro k hk
    refine card_le_one.mp ?_ _ (C.mem_basicKeys.mpr hk) _ (C.mem_basicKeys.mpr B.key)
    rw [C.card_basicKeys A.single he,A.short]
  have hh : tri u v x = {s(v,x),s(u,x),s(u,v)} := by
    rw [book_sides]; ext; simp; tauto
  exact ⟨i,H,H.added_giant h hh A.gap he hn (card_pos.mp (by have := A.bases; omega))⟩

include h in
theorem tickets2 (he : X.entry o = tri u v x) (A : C.MultipleLengths u v x)
    (B : C.Primary s(u,x) a r) (ha : C.OrdinarySpoke a) :
    ∃ N : C.TicketSite (X.entry o), N.DuoRoles ∧ N.fee = shortFee C s(u,x) ∧
      ∀ (K : C.BlockKit) σ c T, T ∈ C.exteriorBases s(u,x) → ¬K.secured true σ c T →
        ¬act s(u,x) a c → N.Due T true c := by
  rw [he]
  exact conditional_site h.feasible A.single (A.spoke_users h B ha)

theorem short_bound (hb : (C.baseTriangles e).card = 2) : shortFee C e ≤ 10 := by
  have hh : C.exteriorBases e ⊆ C.baseTriangles e := fun _ ht => (mem_exteriorBases.mp ht).1
  have h₂ : ((C.exteriorBases e).card : ℚ) ≤ 2 := by exact_mod_cast (card_le_card hh).trans hb.le
  unfold shortFee
  linarith only [h₂]

include h hi hd in
theorem double_heads (he : X.entry o = tri u v x) (A : C.MultipleLengths u v x)
    (B : C.Primary s(u,x) a r) (ha : C.OrdinarySpoke a)
    (hb : (C.baseTriangles s(u,x)).card = 2) (hf : Fair inbox allow) :
    ∃ (Q : X.Orders) (Y : Draw2 V → (V → Bool) → Edges V),
      (∀ z, Cut.Reads 12 (Y z)) ∧
      (∀ z c, ∀ k ∈ Y z c, k ∈ X.entry o ∨ k ∉ extended G F) ∧
      (∀ z c, act s(u,x) a c → s(u,x) ∈ Y z c ∨ r ∈ Y z c) ∧
      (∀ z c, act s(u,x) a c → (C.exteriorBases s(u,x)).Nonempty → s(u,x) ∈ Y z c) ∧
      ((72 * (𝔼 z, 𝔼 c, ((Y z c).card : ℚ)) + shortFee C s(u,x) : ℚ) : ℝ) +
        X.totalOrders P Q + (L.pay M ∅ (X.entry o) s(v,x) : ℝ) ≤ 175/4 ∧
      ∀ (K : C.BlockKit) z σ c T, T ∈ C.basicTriangles s(v,x) →
        ¬K.secured true σ c T → Disjoint T (Y z c) →
        out2 L M X inbox allow o s(v,x) r Q z T := by
  obtain ⟨i,D,_⟩ := double_spoke h A B ha
  obtain ⟨_,W,R,p,q,s,t,J,J',hs,ht,hn,hst,hl⟩ := A.double_lists h hi D
  have F₁ : C.PriorityJoin (X.entry o) W s(v,x) p s := he.symm ▸ J.priority_join hs
  have F₂ : C.PriorityJoin (X.entry o) R s(v,x) q t := he.symm ▸ J'.priority_join ht
  obtain ⟨Q,hcost,hq,hq'⟩ := pair_order h hi L M X P hd F₁ F₂ hn hl
  have hp : s(v,x) ≠ p := fun he => disjoint_left.mp (F₁.separate h.feasible) F₁.first
    (he.symm ▸ F₁.second)
  have hq'' : s(v,x) ≠ q := fun he => disjoint_left.mp (F₂.separate h.feasible) F₂.first
    (he.symm ▸ F₂.second)
  obtain ⟨Y,hY⟩ := two_heads h D (J.priority_join hs) (J'.priority_join ht)
    (permission2 inbox allow hf hp (paid2 L M X o s(v,x) W {s(v,x),p,s}))
    (permission2 inbox allow hf hq'' (paid2 L M X o s(v,x) R {s(v,x),q,t}))
    hst hn (short_bound hb)
  refine ⟨Q,Y,hY.localBits,?_,hY.main,hY.base,?_,?_⟩
  · intro z c k hk
    rw [he]
    rcases hY.own z c k hk with rfl|rfl|rfl
    · exact .inl D.first
    · exact .inl D.second
    exact .inr B.outer
  · have hy := (Rat.cast_le (K := ℝ)).mpr hY.cost
    push_cast at hcost hy ⊢
    linarith only [hcost,hy]
  intro K z σ c T hT hu hm
  rw [hl,mem_insert,mem_singleton] at hT
  rcases hT with rfl|rfl
  · obtain ⟨h₁,h₂⟩ := hY.first z c (BlockKit.unpaid_act hu
      (C.single_edge_blue h.feasible J.first J.left) (C.single_edge_blue h.feasible J.second J.right)) hm
    rw [←he] at h₂
    exact outgoing2 h L M X inbox allow F₁ B.outer h₂ hq z h₁
  obtain ⟨h₁,h₂⟩ := hY.second z c (BlockKit.unpaid_act hu
    (C.single_edge_blue h.feasible J'.first J'.left) (C.single_edge_blue h.feasible J'.second J'.right)) hm
  rw [←he] at h₂
  exact outgoing2 h L M X inbox allow F₂ B.outer h₂ hq' z h₁

include h hi hd in
/-- Section 15, U₂. Every incidence on the empty and short sides has a
local payment or a conditional ticket. Only the indicated basic contacts
on the long demand can be released, and only on heads. -/
theorem receipt2 (he : X.entry o = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅) (B : C.Primary s(u,x) a r)
    (ha : C.OrdinarySpoke a) (hb : (C.baseTriangles s(u,x)).card = 2)
    (hf : Fair inbox allow) :
    Nonempty (Receipt2 L M X P o s(v,x) r inbox allow) := by
  obtain ⟨N,hroles,hfee,ht⟩ := tickets2 h X he A B ha
  obtain ⟨Q,Y,hY,hown,hmain,hbase,hcost,hout⟩ := double_heads h hi L M X P hd inbox allow
    he A B ha hb hf
  obtain ⟨Z,hZ,hz⟩ := A.two_tail h hb
  refine ⟨⟨N,hroles,Q,combine2 C Y Z,tally2 C Y Z,?_,?_,fun z _ => hown z,?_⟩⟩
  · exact fun z => MarkBound.exact_size (fun _ => (hY z).map Finset.card)
  · rw [mean2,hfee]
    have hw := (Rat.cast_le (K := ℝ)).mpr hz
    push_cast at hw hcost ⊢
    linarith only [hw,hcost]
  intro K z b σ c T e k I hn hd
  rw [he] at I
  cases b
  · have hv := (hZ c e (MultipleLengths.where_paid hg I) T I.full).resolve_right (fun hh => hh hd)
    obtain ⟨p,hp,ha⟩ := hv
    exact (hn ⟨p,hp,.inl ha⟩).elim
  have hm : Disjoint T (Y z c) := hd
  have ho := (I.at_outer h.feasible hn).1
  rcases MultipleLengths.where_paid hg I with rfl|rfl
  · rcases ho with ho|ho
    · obtain rfl := B.singleton A.short (I.basic ho)
      have hw := hmain z c (BlockKit.unpaid_act hn I.2.2.2.1 B.trial.blue)
      exact False.elim (hw.elim (disjoint_left.mp hm I.demand_mem)
        (disjoint_left.mp hm (by simp : r ∈ _)))
    have hx := I.option ho
    exact .inl (ht K σ c T hx hn fun ha =>
      disjoint_left.mp hm I.demand_mem (hbase z c ha ⟨_,hx⟩))
  rcases ho with ho|ho
  · exact .inr ⟨rfl,rfl,hout K z σ c T (I.basic ho) hn hm⟩
  have hw := mem_exteriorOptions.mpr ho
  rw [A.spoke_no_outer h hi B ha] at hw
  exact (notMem_empty _ hw).elim

open Draft14.Direct20

include h hi in
/-- If an opposing site is in the main group and also refers this
contact, its only opportunity was a priority split at a shared B.
The request case is kept separate to identify its actual requester. -/
theorem oppose2 (D' : Draft14.Direct20.Policy X) {w' : JointDraw V} {s' : Draft14.Coin V}
    (he : X.entry o = tri u v x) (A : C.MultipleLengths u v x)
    (B : C.Primary s(u,x) a r) (ha : C.OrdinarySpoke a)
    (ho : o ∈ X.outsideSites) (hout : X.entry o ∉ X.shortMembers)
    (hp : D'.L.ask D'.M ∅ (X.entry o) s(v,x) ⊆ D'.pre)
    {Q : X.Orders} (H : out2 D'.L D'.M X inbox allow o s(v,x) r Q (w'.1,s') T)
    (hr : ¬X.ToRegular o T) (hm : D'.refers P w' o T) :
    T ∈ inbox ∧ allow T (s' T) := by
  obtain ⟨_,hopen,hout'⟩ := H
  obtain ⟨_,j,_,_,g,t,J,rfl,hcase⟩ := hout'.resolve_left (fun h => hr h.1)
  obtain ⟨i,_,A'⟩ := double_spoke h A B ha
  rw [←he] at A'
  obtain ⟨hs,_,hn⟩ := missed_main h hi X P D' A' J (fun he => hopen (by simp [he])) hp ho hout hm
  rcases hcase with hk|hh|hh
  · exact ((mem_sdiff.mp (D'.L.ask_sub D'.M ∅ hk)).2 hs).elim
  · exact hh
  exact (hn hh.2).elim
end
end Tuza.ColorPlan.RegularIndex.Direct15
