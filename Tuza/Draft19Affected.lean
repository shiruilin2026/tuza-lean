import Tuza.Draft19Keep
import Tuza.Sub18Simultaneous

/-! ## Nonduplication of the accounts affected by the §19 substitutions -/
namespace Tuza.ColorPlan.Draft19.Batch
open Finset Sym2 FullCut RegularIndex
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {B : Batch C J} {h : IsOptimal (triangles G) F}
    {E : Finset (Edges V)} {P : ∀ i : E, C.TicketSite i.val}
    {T S : Edges V} {p q r : Sym2 V}
namespace Setup
variable {R : B.Setup h P} {X : C.RegularIndex} {K : C.BlockKit}
    {hi : C.DistinctInputs} {Y : C.ScarceTable}
    {Q : C.scarceSites → Finset (Sym2 V)} {U : C.MarkBuy}

/-- The data in the request lists, before any move is made. -/
structure Affected (R : B.Setup h P) (Y : C.ScarceTable)
    (Q : C.scarceSites → Finset (Sym2 V)) where
  senders : Finset J
  receipt : senders → C.Short19Request
  unpaired : senders ⊆ B.singlesLeft
  price : ∀ i : senders, R.tariff i = 43/4
  source : ∀ i : senders, (receipt i).source = B.single i
  contact : ∀ i : senders, (receipt i).contact = B.request i
  priority : ∀ i, Y.rate (receipt i).dest = .C4
  sole : ∀ i, Q (receipt i).dest = {(receipt i).red}

namespace Affected
variable (A : R.Affected Y Q)

def pair (i : A.senders) :=
  Classical.choice (R.exceptional (A.price i) (A.source i) (A.contact i))

def sender (i : A.senders) : B.Index P := .inl ⟨i.val,(A.pair i).outer⟩
def user (i : A.senders) : B.Index P := .inr ⟨(A.pair i).site,(A.pair i).slot⟩
def book (i : A.senders) := (R.A.row (A.sender i)).book

theorem paid (i : A.senders) : R.A.restricted18 (A.book i) := by
  by_contra hn
  unfold book sender at hn
  have hp := A.price i
  rw [tariff,dite_eq_left (A.pair i).outer,TicketSheet.tariff18,ite_eq_right hn] at hp
  norm_num at hp

theorem prime (i : A.senders) : (R.A.row (A.sender i)).role = .prime := by
  rw [sender,R.first,(B.use_spec h _).2.2.1]

theorem light (i : A.senders) :
    (R.A.row (A.user i)).role = .light ∧ (R.A.row (A.user i)).book = A.book i := by
  rw [user,R.other]
  exact ⟨(A.pair i).light,(A.pair i).same⟩

theorem only (i : A.senders) (k : B.Index P) (hk : (R.A.row k).book = A.book i) :
    k = A.sender i ∨ k = A.user i := by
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
    apply R.A.at_pair k h.feasible (hk.trans (A.light i).2.symm)
    exact card_le_one.mp hl.le _ hm _
      ((R.A.belongs _).mpr ⟨_,(A.light i).2,(A.light i).1,rfl⟩)
  case both => exact (notMem_empty _ (card_eq_zero.mp hb ▸ hm)).elim
  case heads => exact (notMem_empty _ (card_eq_zero.mp hh ▸ hm)).elim
  case late => exact (notMem_empty _ (hz ▸ hm)).elim

theorem bases : Function.Injective A.book := by
  intro i j he
  have h' := (A.only j (A.sender i) he).resolve_right (by simp [sender,user])
  unfold sender at h'
  have he' := congrArg Subtype.val (Sum.inl.inj h')
  exact Subtype.ext he'

theorem users : Function.Injective A.user := by
  intro i j he
  apply A.bases
  exact (A.light i).2.symm.trans ((congrArg (fun k => (R.A.row k).book) he).trans (A.light j).2)

theorem recipients : Function.Injective (fun i => (A.receipt i).dest) := by
  intro i j he
  have hr := A.sole i
  rw [show (A.receipt i).dest = (A.receipt j).dest from he,A.sole] at hr
  have hs := ((A.receipt i).same_contact h.feasible Y (A.receipt j) he
    (singleton_injective hr).symm).2
  rw [A.source,A.source] at hs
  exact Subtype.ext (B.unique hs)

def coincident := univ.filter (fun i : A.senders =>
  ((P (A.pair i).site).request (A.pair i).slot).a = (A.pair i).pair.y)

end Affected

end Setup
end
end Tuza.ColorPlan.Draft19.Batch
