import Tuza.Sub18Retained

/-! # Determine each actual exceptional site and its one light neighbor -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut RegularIndex
namespace WeakBatch
variable {K : C.BlockKit} {B : WeakBatch K} {h : IsOptimal (triangles G) F}
    {E : C.PrimeBatch J} {ι : Type*} [Fintype ι] {N : ι → C.Nomination}
    {A : C.TicketSheet (B.Line J ι)} {I : Type*} [Fintype I]

structure RestrictedCohort (S : B.Schema h E N A) (I : Type*) where
  Y : C.ScarceTable
  extra : I → C.Short19Request
  off : ∀ i, E.single i ∉ C.scarceSites
  dest : E.singlesLeft → C.scarceSites
  meet : ∀ i : E.singlesLeft, ¬Disjoint (E.request i) (dest i).val

namespace RestrictedCohort
variable {S : B.Schema h E N A} (H : RestrictedCohort S I)

def inbox := mixedInbox h H.extra E H.off H.dest H.meet

def bad := univ.filter fun i : E.singlesLeft =>
  (A.unpairedRate (B.loc ι i) : ℝ) < H.Y.debit19 H.inbox (.inr i)

def receipt (i : H.bad) := E.sendTo h H.off H.dest H.meet i.val
def sender (i : H.bad) := E.row h i.val

theorem outside (i : E.singlesLeft) (hi : i ∉ H.bad) :
    H.Y.debit19 H.inbox (.inr i) ≤ (A.unpairedRate (B.loc ι i) : ℝ) :=
  le_of_not_gt fun hu => hi (mem_filter.mpr ⟨mem_univ _,hu⟩)

theorem flagged (i : H.bad) :
    H.Y.rate (H.receipt i).dest = .C4 ∧
    (ScarceTable.labels19 H.inbox (H.receipt i).dest).card = 1 ∧
    (∀ k, (H.sender i).book = (E.row h k).book → i.val.val = k) ∧
    (A.rangeAt (H.sender i).book .heads).card = 0 ∧
    (A.rangeAt (H.sender i).book .light).card = 1 :=
  S.excess H.Y H.inbox i.val (.inr i.val) (mem_filter.mp i.property).2

theorem books : Function.Injective (fun i => (H.sender i).book) :=
  fun i j hh => Subtype.ext (Subtype.ext ((H.flagged i).2.2.1 j.val hh))

theorem targets : Function.Injective (fun i => (H.receipt i).dest) := by
  intro i j hij
  have hi := (H.flagged i).2.1
  change (ScarceTable.labels19 H.inbox (E.sendTo h H.off H.dest H.meet i.val).dest).card = 1 at hi
  change (E.sendTo h H.off H.dest H.meet i.val).dest =
    (E.sendTo h H.off H.dest H.meet j.val).dest at hij
  rw [E.target] at hi
  rw [E.target,E.target] at hij
  by_contra hn
  have hh := two_senders h H.Y H.extra E H.off H.dest H.meet i.val
    (.inl ⟨j.val,fun he => hn (Subtype.ext he.symm),hij.symm⟩)
  change 2 ≤ (ScarceTable.labels19 H.inbox (H.dest i.val)).card at hh
  omega

theorem witness (i : H.bad) :
    ∃ k, (A.row k).role = .light ∧ (A.row k).book = (H.sender i).book ∧
      Nonempty (RestrictedPair (H.sender i) (A.row k) (H.receipt i)) := by
  let j := B.loc ι i.val.val
  have hj : A.row j = H.sender i := S.prime _
  have hp : (A.row j).role = .prime := by rw [hj]; exact E.row_prime h _
  have hl : (A.rangeAt (A.row j).book .light).card = 1 := by
    rw [hj]; exact (H.flagged i).2.2.2.2
  obtain ⟨k,hn,hr,he,_⟩ := A.sole_light h j hp hl
  rw [← hj]
  refine ⟨k,hr,he,A.twin h j k hn he ?_⟩
  rw [hj]
  exact E.mixed h H.off H.dest H.meet i.val

def lightIndex (i : H.bad) := (H.witness i).choose
def light (i : H.bad) := A.row (H.lightIndex i)
def pair (i : H.bad) : RestrictedPair (H.sender i) (H.light i) (H.receipt i) :=
  Classical.choice (H.witness i).choose_spec.2.2

theorem lights : Function.Injective H.lightIndex := by
  intro i j he
  apply H.books
  have hi : (A.row (H.lightIndex i)).book = (H.sender i).book := (H.witness i).choose_spec.2.1
  rw [he] at hi
  exact hi.symm.trans (H.witness j).choose_spec.2.1

end RestrictedCohort
end WeakBatch

end
end Tuza.ColorPlan

