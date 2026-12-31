import Tuza.SinglePriority
import Tuza.ShortRequests
import Tuza.ThirdPrice

/-! # Drawing the two unpriced forms of permission in Lemma 17.1 -/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace ThirdGrowth
variable (A : C.ThirdGrowth S f g m r) (H : C.SideBase S f m a d r)
    (J : C.SideBase S f g b l t) (W : C.CommonContact S T f n t)
    (ht : t ∉ extended G F) (X : C.RegularIndex) (P : X.Plans) (K : C.BlockKit)

open Tuza.Credits.Priority

abbrev OrderDraw (V : Type*) := Equiv.Perm (Finset (Sym2 V))

def before (S T : Finset (Sym2 V)) (π : OrderDraw V) := key π S < key π T

include W

theorem paired :
    (𝔼 π, bit (before S T π)) = 1/2 ∧
    (𝔼 π, bit (before T S π)) = 1/2 ∧
    ∀ π, before S T π ↔ ¬before T S π := by
  refine ⟨wins_pair W.ne,wins_pair W.ne.symm,?_⟩
  intro π
  unfold before
  exact ⟨fun hl => not_lt.mpr hl.le,fun hn =>
    (le_of_not_gt hn).lt_of_ne fun he => W.ne (key_injective π he)⟩

abbrev DrawR (V : Type*) := Draw (Finset (Sym2 V))

def part (f n t : Sym2 V) (m : ℕ) (hm : m ≤ 72) (u : DrawR V) :=
  (Policy.portion m hm).granted true (u {f,n,t})

theorem portions (v : ℕ) (hv : 36 ≤ v) (hv' : v ≤ 72) :
    (1/2 ≤ 𝔼 u, bit (part f n t v hv' u)) ∧
    ∃ B : Purchase (Finset (Sym2 V)) V, Tuza.Requests.bill B = (v : ℚ)/4 ∧
      ∀ u c, part f n t v hv' u → act f n c → n ∈ B true u c := by
  refine ⟨(split_permission ({f,n,t} : Finset _) v hv').2.1 hv,
    buy (take (Policy.portion v hv') {f,n,t} (act f n)) n,?_,?_⟩
  · rw [bill_buy]
    exact (split_cost W.triad _ v hv').1
  exact fun u c hp ha => mem_buy ⟨hp,ha⟩

include h A H J

theorem paired_cost (D : C.Tests f R) (hA : {g,p,r} ∈ triangles G) :
    22 + 116 * (𝔼 c, ((shortSpoke g p m a b r c).card : ℚ)) +
      15/2 + 15/2 +
      (72 * (𝔼 π, mass (permittedTake f n R (before S T) π)) - 39/4 * R.card) ≤ 86 :=
  A.shared_fair h J H hA W D _ (paired W).1.ge le_rfl le_rfl

theorem portion_cost (D : C.Tests f R) (hA : {g,p,r} ∈ triangles G)
    (v : ℕ) (hv : 36 ≤ v) (hv' : v ≤ 72) :
    22 + 116 * (𝔼 c, ((shortSpoke g p m a b r c).card : ℚ)) +
      15/2 + 15/2 +
      (72 * (𝔼 u, mass (permittedTake f n R (part f n t v hv') u)) - 39/4 * R.card) ≤ 86 :=
  A.shared_fair h J H hA W D _ (portions W v hv hv').1 le_rfl le_rfl

end ThirdGrowth
end
end Tuza.ColorPlan
