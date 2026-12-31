import Tuza.Direct20Scarce
import Tuza.LocalFanGroup
import Tuza.LocalKLabels

/-! ## Section 20. The three families on common draws

At a contact between members of these families the two exact missed
conditions cannot hold simultaneously. K and Y purchases are kept apart
from the priority purchases so that the latter may enter the §18 switch.
The sum of their costs includes the regular orders exactly once. -/
namespace Tuza.ColorPlan.RegularIndex.Draft14.Direct20
open Finset Sym2 FullCut Tuza.Requests
open Credits (bit)
open Credits.Priority (key wins_pair)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {K : C.BlockKit} {P : X.Plans}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {S T W Z : Edges V} {e f g p r k t : Sym2 V} {i j : Fin (singleCount F)}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {w : JointDraw V} {s : Coin V}


namespace Policy
variable (D : Policy X)
include h hi

theorem against_fan (J : C.PriorityJoin S T e f r) (H : C.AtY S e)
    (hm : D.missed P w T f e r) : False := by
  rcases D.coarse h hi J.flip hm with hy|hp|hk
  · exact H.no_common h J (AtY.faces hy)
  · exact main_cross J H (.inl hp.2.1) h hi
  exact main_cross J H (.inr hk.2.1) h hi

theorem opposed (J : C.PriorityJoin S T e f r)
    (hm : D.missed P w S e f r) (hn : D.missed P w T f e r) : False := by
  have hu := hm
  rcases hm with ⟨hy,rfl,_⟩|⟨a,rfl,rfl,_,ha⟩|⟨_,hk⟩
  · exact D.against_fan h hi J (D.fan _ hy) hn
  · rcases hn with ⟨hy,rfl,_⟩|⟨d,rfl,rfl,_,hd⟩|⟨_,hl⟩
    · exact D.against_fan h hi J.flip (D.fan _ hy) hu
    · rw [insert_comm] at hd
      exact hd ((D.Y.internal h hi D.L D.M D.pre X P D.Q a d J w.1).resolve_left ha)
    rw [insert_comm] at hl
    exact D.Y.no_referral h hi D.L D.M D.pre X P D.Q a w.2 J ha hl
  rcases hn with ⟨hy,rfl,_⟩|⟨d,rfl,rfl,_,hd⟩|⟨_,hl⟩
  · exact D.against_fan h hi J.flip (D.fan _ hy) hu
  · rw [insert_comm] at hk
    exact D.Y.no_referral h hi D.L D.M D.pre X P D.Q d w.2 J.flip hd hk
  rw [insert_comm] at hl
  exact D.L.no_conflict h D.M D.prepaid hk hl J

end Policy

namespace Book
variable {h} {D : Policy X} (R : Book D h K P)
    {A : Finset C.scarceSites} {B : C.MarkBuy} {Q : X.Orders}

def Route (A : Finset C.scarceSites) (w : JointDraw V) (B : C.MarkBuy) (Q : X.Orders) :=
  ∀ b σ c, ∀ S ∈ X.mainGroup, ∀ T e k, C.Incidence S T e k →
    (¬ C.Dispensable S T ∨ C.BasicKey e k) → ¬ K.secured b σ c T →
    Disjoint T (B b σ c) → Disjoint T (R.buy A w.1 b σ c) →
    (∀ i, ¬ (R.tickets i).Due T b c) → D.exceptions A b T →
    b = true ∧ ∃ U f r, C.PriorityJoin S U e f r ∧ T = {e,f,r} ∧ D.missed P w S e f r ∧
      ¬ C.Dispensable U T ∧ (∀ z, U = X.single z → ∀ v, e ∈ (Q v z f).active true)

include hi in
theorem outward (hr : R.Route A w B Q) (hs : S ∈ X.mainGroup)
    (I : C.Incidence S T e k) (hd : ¬ C.Dispensable S T ∨ C.BasicKey e k)
    (hn : ¬ K.secured b σ c T) (hb : Disjoint T (B b σ c))
    (hg : Disjoint T (R.buy A w.1 b σ c)) (hl : ∀ i, ¬(R.tickets i).Due T b c)
    (hx : D.exceptions A b T) :
    b = true ∧ ∃ U f r, C.PriorityJoin S U e f r ∧ T = {e,f,r} ∧ D.missed P w S e f r ∧
      U ∉ X.mainGroup ∧ ¬ C.Dispensable U T ∧ (∀ z, U = X.single z → ∀ v, e ∈ (Q v z f).active true) := by
  obtain ⟨rfl,U,f,r,J,rfl,hm,hu,hq⟩ := hr b σ c S hs T e k I hd hn hb hg hl hx
  refine ⟨rfl,U,f,r,J,rfl,hm,?_,hu,hq⟩
  intro hU
  obtain ⟨_,W,g,t,J',he,hM,_⟩ := hr true σ c U hU _ _ _ (partner J h.feasible)
    (.inl hu) hn hb hg hl hx
  obtain ⟨rfl,rfl⟩ := reverse_edges J J' he h
  exact D.opposed h hi J hm hM

variable (A : Finset C.scarceSites)

structure Team where
  extra : JointDraw V → C.MarkBuy
  u : JointDraw V → C.MarkTally
  orders : JointDraw V → X.Orders
  bound : ∀ w, C.MarkBound (extra w) (u w) 12 (X.fanMembers.card + 2 * X.shortMembers.card)
  price : (𝔼 w, (C.tallyWeight (u w) + C.tallyWeight (R.tally A w.1) +
      X.totalOrders P (orders w))) + R.fees + 86 * A.card ≤
    86 * (team X).card + D.openPrice A
  route : ∀ w, R.Route A w (extra w) (orders w)

set_option maxHeartbeats 1800000 in
include hi in
theorem install (ha : D.permitted A) : Nonempty (R.Team A) := by
  obtain ⟨Y,Q,y,hY,hy,hf⟩ := X.pay_Y_local h hi P K D.long D.tests D.fan D.joined
  obtain ⟨Z,V',z,hZ,hz,hk⟩ := D.L.pool_settles_local h hi D.M D.prepaid K X P
  let O := D.Y.orders X D.Q h.feasible
  let L (ρ : PageDraw V) (b : Bool) := if b then Q else V' ρ
  let M (ρ : PageDraw V) (b : Bool) := if b then O else X.combineOrders (L ρ)
  refine ⟨⟨fun w b σ c => Y b σ c ∪ Z w.2 b σ c,
    fun w b σ c => y b σ c + z w.2 b σ c,fun w => X.combineOrders (M w.2),
    fun w => hY.union (hZ w.2),?_,?_⟩⟩
  · let a (π : Order V) := C.tallyWeight (R.tally A π) + X.totalOrders P O
    let d (ρ : PageDraw V) := C.tallyWeight (z ρ) + X.totalOrders P (V' ρ)
    have hc (w : JointDraw V) :
        C.tallyWeight (fun b σ c => y b σ c + z w.2 b σ c) + C.tallyWeight (R.tally A w.1) +
          X.totalOrders P (X.combineOrders (M w.2)) ≤
        C.tallyWeight y + X.totalOrders P Q + a w.1 + d w.2 := by
      rw [C.tally_add]
      unfold a d M L
      linarith only [X.paired_price P O (X.combineOrders (L w.2)),X.paired_price P Q (V' w.2)]
    refine (add_le_add (add_le_add (expect_le_expect (s := univ) fun w _ => hc w) le_rfl)
      le_rfl).trans ?_
    rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const,mean_first a,mean_second d]
    unfold a d O
    rw [expect_add_distrib,Fintype.expect_const]
    have hq := D.openPrice_eq ha
    rw [Policy.price,Policy.priceY] at hq
    rw [team_size,X.main_card,Nat.cast_add,Nat.cast_add]
    linarith only [hz,hy,R.price ha,hq,Nat.cast_nonneg (α := ℝ) X.fanMembers.card]
  intro w b σ c S hs T e k I hd hn hb hg hl hx
  have hq (j : Bool) (l : X.sites) (f : Sym2 V) (v) (hmem : e ∈ (L w.2 j v l f).active true) :
      e ∈ (X.combineOrders (M w.2) v l f).active true :=
    X.combineOrders_sub (M w.2) false v l f true (X.combineOrders_sub (L w.2) j v l f true hmem)
  rcases mem_union.mp hs with hs|hs
  · obtain ⟨rfl,rfl,⟨U,f,r,J,rfl,ht⟩,ho⟩ := hf b σ c S hs T e k I hn (hb.mono_right subset_union_left)
    refine ⟨rfl,U,f,r,J,rfl,.inl ⟨hs,rfl,ht⟩,((D.fan S hs).restrictions h hi J).1,?_⟩
    rintro l rfl v
    exact hq true l f v (ho l f r J v)
  rcases mem_union.mp hs with hs|hs
  · let a : C.scarceSites := ⟨S,hs⟩
    obtain ⟨rfl,he,hk',hu,U,f,_,J,rfl,hU⟩ := R.failed hi ha (a := a) I hd hn hg hl hx
    subst e
    refine ⟨rfl,U,f,k,J,rfl,.inr (.inl ⟨a,rfl,rfl,hk',hu⟩),hU,?_⟩
    rintro l rfl v
    exact X.combineOrders_sub (M w.2) true v l f true
      (D.Y.order_regular h hi D.L D.M D.pre X P D.Q a J hu v)
  obtain ⟨hr,ho⟩ := hk w.2 b σ c S hs T e k I hn (hb.mono_right subset_union_right)
  obtain ⟨_,he,hcoin,⟨m,j,E,_⟩,hnot,U,f,r,J,hT⟩ := id hr
  subst T b e
  have H : shortLaw C S (D.L.long S) f r := ⟨_,_,_,_,_,E,hnot⟩
  refine ⟨rfl,U,f,r,J,rfl,.inr (.inr ⟨hs,hr⟩),short_required h hi J H,?_⟩
  rintro l rfl v
  exact hq false l f v (ho l f r J rfl v)

end Book
end
end Tuza.ColorPlan.RegularIndex.Draft14.Direct20
