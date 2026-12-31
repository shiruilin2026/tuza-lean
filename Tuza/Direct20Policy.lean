import Tuza.Draft22Mixed
import Tuza.Draft18Lists
import Tuza.Draft19Restricted
import Tuza.Close18C4
import Tuza.LocalReceiptPages

/-! ## Sections 14, 15 and 20. The lists before the draw

Keep the actual test sets at the three classes. A site of K may already
have been prepaid by an external requester. The priority comparisons
use the remaining singletons of the fixed matching. -/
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

structure Policy (X : C.RegularIndex) where
  L : C.KLabels X.shortMembers
  M : ShortGrouping X.shortMembers L.red L.spoke
  pre : Finset (Edges V)
  Y : C.ScarceTable
  normalized : Y.normalized
  Q : C.scarceSites → Edges V
  valid : ∀ i, Q i ⊆ C.basicKeys (Y.first i)
  long : Edges V → Sym2 V
  tests : Edges V → Edges V
  fan : ∀ S ∈ X.fanMembers, C.AtY S (long S)
  joined : ∀ S ∈ X.fanMembers, ∀ e ∈ tests S, ∃ T r, C.PriorityJoin S T (long S) e r

namespace Policy
variable (D : Policy X)

def sole (a : C.scarceSites) := D.Y.rate a = .C4 ∧ (D.Q a).card = 1

def permitted (A : Finset C.scarceSites) := ∀ a ∈ A, D.sole a

def priceK : ℝ := ∑ S ∈ X.shortMembers,
  if S ∈ D.pre then (C.priceK S (D.L.long S) (D.L.short S) : ℝ) else 0

def priceY : ℝ := 9 * (∑ S ∈ X.fanMembers, (D.tests S).card : ℕ)

def price : ℝ := D.priceK + D.priceY + D.Y.revenue D.Q

def duty (P : X.Plans) (a : C.scarceSites) := D.Y.obligation D.L D.M D.pre X P D.Q a

def prepaid := D.Y.enlarged D.L D.M D.pre D.Q

/-- The exact event, on heads, on which the three classes can delegate.
The ordinary rule of §14 will be a consequence of this description. -/
def missed (P : X.Plans) (w : JointDraw V) : GroupLaw V := fun S e f r =>
  (S ∈ X.fanMembers ∧ e = D.long S ∧ f ∉ D.tests S) ∨
  (∃ a : C.scarceSites, a.val = S ∧ e = D.Y.first a ∧ r ∉ D.Q a ∧
    ¬D.duty P a w.1 {e,f,r} r) ∨
  (S ∈ X.shortMembers ∧ D.L.referral D.M D.prepaid w.2 true S {e,f,r} e)

def refers (P : X.Plans) (w : JointDraw V) := X.Delegates X.mainGroup (D.missed P w)

theorem priceK_eq :
    ∑ T ∈ X.shortMembers, D.L.budget D.pre T = 86 * X.shortMembers.card + D.priceK := by
  simp only [KLabels.budget,priceK,sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm _ (86 : ℝ)]

theorem sole_duty {a : C.scarceSites} (ha : D.sole a) (P : X.Plans) :
    D.duty P a = redDuty (D.Q a) := by
  rw [duty,ScarceTable.obligation,ha.1,ScarceRate.demand]

theorem sole_revenue {a : C.scarceSites} (ha : D.sole a) :
    ScarceRate.incoming (D.Q a).card (D.Y.rate a) = 12 := by
  norm_num [ha.1,ha.2,ScarceRate.incoming]

/-- Excluded sole recipients are paid through the restricted D′ purchase. -/
def openPrice (A : Finset C.scarceSites) : ℝ :=
  D.priceK + D.priceY + ∑ a ∈ univ \ A, (ScarceRate.incoming (D.Q a).card (D.Y.rate a) : ℝ)

theorem openPrice_eq {A : Finset C.scarceSites} (ha : D.permitted A) :
    D.openPrice A + 12 * A.card = D.price := by
  let g (a : C.scarceSites) : ℝ := ScarceRate.incoming (D.Q a).card (D.Y.rate a)
  have hz : ∑ a ∈ A, g a = 12 * (A.card : ℝ) := by
    rw [sum_congr (s₂ := A) (g := fun _ => (12 : ℝ)) rfl
      (fun a he => by simp [g,D.sole_revenue (ha a he)]),sum_const,nsmul_eq_mul,mul_comm]
  rw [openPrice,price,ScarceTable.revenue,←hz,add_assoc]
  exact congrArg (_ + ·) (sum_sdiff (f := g) (subset_univ _))

end Policy
end
end Tuza.ColorPlan.RegularIndex.Draft14.Direct20
