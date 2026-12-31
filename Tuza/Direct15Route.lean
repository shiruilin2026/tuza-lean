import Tuza.Direct15Heads
import Tuza.UnsharedCarrier
import Tuza.Draft14ExactMean

/-! # Section 15. The actual opposite single of a missed U contact
Regular orders and K prepayments are fixed before the draw. The other
long designations share a single priority order. -/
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


variable {o j' : Fin (singleCount F)} {π : Order V} {σ : C.B → Fin 3} {c : V → Bool}

/-- No further permission is given to an eligible K with a non-obligation.
The set of such K recipients is fixed before the priority draw. -/
def preK (X : C.RegularIndex) (o : Fin (singleCount F)) (f : Sym2 V)
    (inbox : Finset (Edges V)) :=
  if inbox.Nonempty then ∅ else L.ask M ∅ (X.entry o) f

def debitK (X : C.RegularIndex) (o : Fin (singleCount F)) (f : Sym2 V)
    (inbox : Finset (Edges V)) : ℝ :=
  ((∑ T ∈ preK L M X o f inbox, C.priceK T (L.long T) (L.short T) : ℚ) : ℝ)

def transfer (inbox : Finset (Edges V)) : ℝ := if inbox.Nonempty then 17/2 else 0

/-- Every representation of this long edge by an A and an exterior J
places the contact on one of their two red classes. -/
def SharedArm (X : C.RegularIndex) (o : Fin (singleCount F)) (f t : Sym2 V) : Prop :=
  ∀ {e m a r i p q d l}, C.Giant (X.entry o) f e m a r i →
    C.SideBase (X.entry o) f p q d l → l ∉ extended G F → r = t ∨ l = t

/-- The sender-side conclusions at the actual partner. In the last field
the exceptional U₂ adjacency is precisely the all-marked issued case. -/
structure Opposite (L : C.KLabels D) (M : ShortGrouping D L.red L.spoke) (X : C.RegularIndex)
    (o j' : Fin (singleCount F)) (f g t : Sym2 V) (π : Order V) : Prop where
  join : C.PriorityJoin (X.entry o) (X.entry j') f g t
  outside : j' ∈ X.outsideSites
  other : o ≠ j'
  fan : ¬ C.AtY (X.entry j') g
  parallel : ¬ C.PriorityP (X.entry j') g
  separate : ∀ e s, ¬ C.PriorityL (X.entry j') g e s
  prior : X.entry j' ∉ L.ask M ∅ (X.entry o) f →
    C.AtM (X.entry j') g ∨ C.PriorityBC (X.entry j') g ∨ X.AddedReceiver j' g t →
    key π f < key π g
  shared : X.entry j' ∉ L.ask M ∅ (X.entry o) f →
    SharedArm X o f t → key π f < key π g

def outU (o : Fin (singleCount F)) (f : Sym2 V) (Q : X.Orders)
    (π : Order V) (T : Edges V) : Prop :=
  T ∈ C.basicTriangles f ∧
    ((X.ToRegular o T ∧ X.fulfills o T Q true) ∨
    (¬X.ToRegular o T ∧ ∃ j' g t, T = {f,g,t} ∧ Opposite L M X o j' f g t π))

include h in
theorem shared_slot
    (A : C.Giant (X.entry o) f e m a r i)
    (J : C.PriorityJoin (X.entry o) (X.entry j') f g t)
    (hr : ∀ z, X.entry j' ≠ X.single z)
    (hk : X.entry j' ∉ L.ask M ∅ (X.entry o) f)
    (he : t = r ∨ t = l) :
    X.entry j' ∈ L.outstanding M ∅ X (X.entry o) f r d l := by
  refine mem_sdiff.mpr ⟨J.slot_site h.feasible (mem_union_left _
    (mem_filter.mpr ⟨C.mem_basicTriangles.mpr ⟨J.contact,g,C.single_nonbase h.feasible J.right
    J.second,t,J.outer,rfl⟩,?_⟩)),?_⟩
  · rcases he with rfl|rfl <;> simp
  rintro hw
  rcases mem_union.mp hw with hw|hw
  · obtain ⟨z,_,hz⟩ := mem_image.mp (mem_inter.mp hw).2
    exact hr z hz.symm
  exact hk (mem_inter.mp hw).1

include h hi in
theorem prior_of_slot
    (A : C.Giant (X.entry o) f e m a r i)
    (U : C.SideBase (X.entry o) f p q d l) (hl : l ∉ extended G F)
    (J : C.PriorityJoin (X.entry o) (X.entry j') f g t)
    (hr : ∀ z, X.entry j' ≠ X.single z)
    (hk : X.entry j' ∉ L.ask M ∅ (X.entry o) f)
    (hv : X.entry j' ∈ L.outstanding M ∅ X (X.entry o) f r d l → key π f < key π g)
    (H : C.AtM (X.entry j') g ∨ C.PriorityBC (X.entry j') g ∨ X.AddedReceiver j' g t) :
    key π f < key π g := by
  apply hv
  rcases or_assoc.mpr H with H|⟨g',a',s',j,B,D,hh⟩
  · have he : t = r ∨ t = l := by
      by_contra! ht
      exact H.elim (J.giant_no_M h A U ht.1 ht.2) (J.giant_no_BC h hi A U ht.1 ht.2)
    exact shared_slot h L M X A J hr hk he
  exact L.remaining h hi M ∅ X A U hl J B D hh hk hr


include h hi in
/-- Every unbought long basic goes to a regular order or an actual
opposing single. In particular there is no payment to a two-spoke fan. -/
theorem outgoing
    (A : C.Giant (X.entry o) f e m a r i)
    (U : C.SideBase (X.entry o) f p q d l) (hl : l ∉ extended G F)
    (K : C.BlockKit) (hn : ¬K.secured true σ c T) (ht : T ∈ C.basicTriangles f)
    (hv : ∀ W ∈ L.outstanding M ∅ X (X.entry o) f r d l, ∀ g t,
      C.PriorityJoin (X.entry o) W f g t → key π g < key π f → ¬act f g c) :
    outU L M X o f (X.headOrders (X.entry o) f
      (X.outerNeighbors (X.entry o) f) h.feasible) π T := by
  refine ⟨ht,?_⟩
  by_cases hr : X.ToRegular o T
  · exact .inl ⟨hr,X.long_fulfills h A.first ht⟩
  refine .inr ⟨hr,?_⟩
  obtain ⟨ht,g,hg,t,ho,rfl⟩ := C.mem_basicTriangles.mp ht
  obtain ⟨W,hW,hw,hgW⟩ := A.giant h hg ho ht
  obtain ⟨j',rfl⟩ := (X.mem _).mp hW
  have J : C.PriorityJoin (X.entry o) (X.entry j') f g t := ⟨A.single,hW,A.first,hgW,ho,ht⟩
  have hz : ∀ z, X.entry j' ≠ X.single z := by
    intro z he
    rw [he] at J
    exact hr ⟨z,_,_,_,(J.common h.feasible).swap,insert_comm _ _ _⟩
  have hwin (hw' : X.entry j' ∈ L.outstanding M ∅ X (X.entry o) f r d l) : key π f < key π g := by
    have hne : f ≠ g := fun he => disjoint_left.mp (J.separate h.feasible) J.first (he.symm ▸ J.second)
    exact lt_of_le_of_ne (not_lt.mp fun he => hv _ hw' g t J he
      (BlockKit.unpaid_act hn (C.single_edge_blue h.feasible A.single A.first)
        (C.nonbase_blue hg))) (fun he => hne (key_injective π he))
  refine ⟨j',g,t,rfl,J,mem_sdiff.mpr ⟨mem_univ _,fun hR => hz ⟨j',hR⟩ rfl⟩,
    fun he => hw (congrArg X.entry he.symm),J.giant_no_Y h hi A,
    J.giant_no_P h hi A U hl,fun _ _ => J.giant_no_L h hi A U hl,
    fun hk => prior_of_slot h hi L M X A U hl J hz hk hwin,?_⟩
  exact fun hk hs => hwin (shared_slot h L M X A J hz hk ((hs A U hl).imp Eq.symm Eq.symm))

/-- Extend the priority purchase to both branches by paying every
crossing on tails. -/
def bothBuy (C : ColorPlan G F) (f : Sym2 V) (Z : Order V → (V → Bool) → Edges V)
    (π : Order V) : C.MarkBuy :=
  fun b _ c => if b then Z π c else crossingPay f c

def bothCount (C : ColorPlan G F) (f : Sym2 V) (Z : Order V → (V → Bool) → Edges V)
    (π : Order V) : C.MarkTally :=
  fun b σ c => ((bothBuy C f Z π b σ c).card : ℝ)

theorem bothCost (he : f ∈ G.edgeSet) (Z : Order V → (V → Bool) → Edges V) :
    (𝔼 π, C.tallyWeight (bothCount C f Z π)) =
      ((22 + 72 * (𝔼 π, 𝔼 c, ((Z π c).card : ℚ)) : ℚ) : ℝ) := by
  have hh (π : Order V) : C.tallyWeight (bothCount C f Z π) =
      ((72 * (𝔼 c, ((Z π c).card : ℚ)) + 44 * (1/2) : ℚ) : ℝ) := by
    unfold bothCount
    rw [C.tally_exact]
    simp only [markBill,bothBuy,Bool.false_eq_true,↓reduceIte,Fintype.expect_const,crossing_mean he]
  simp only [hh,Rat.cast_add,expect_add_distrib,Fintype.expect_const]
  simp [Fintype.expect_eq_sum_div_card]
  rw [←mul_sum]
  ring
end
end Tuza.ColorPlan.RegularIndex.Direct15

