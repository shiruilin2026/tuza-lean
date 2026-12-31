import Tuza.ShortBill

/-! # Long-edge priority splits and the one-addition price (§15) -/

namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open Tuza.Credits.Priority

def priorityTake (f : Sym2 V) (R : Finset (Sym2 V)) (π : Equiv.Perm (Sym2 V)) (c : V → Bool) :=
  if longTake f (earlier π f R) c then ({f} : Finset _) else ∅

omit [DecidableEq V] in
theorem priorityTake_covers {π : Equiv.Perm (Sym2 V)} {c : V → Bool}
    (hne : f ≠ g) (he : g ∈ R) (hf : f ∈ W) (ha : act f g c) :
    f ∈ priorityTake f R π c ∨ g ∈ priorityTake g W π c := by
  rcases lt_or_gt_of_ne (fun he => hne (key_injective π he) : key π f ≠ key π g) with hl|hl
  · have h₁ : longTake g (earlier π g W) c := ⟨_,mem_filter.mpr ⟨hf,hl⟩,ha.2,ha.1⟩
    exact .inr (by simp [priorityTake,h₁])
  have h₁ : longTake f (earlier π f R) c := ⟨_,mem_filter.mpr ⟨he,hl⟩,ha⟩
  exact .inl (by simp [priorityTake,h₁])

theorem priorityTake_price (hf : IsFeasible (triangles G) F) (he : f ∈ G.edgeSet)
    (D : C.Tests f R) (hne : f ∉ R) :
    72 * (𝔼 π, 𝔼 c, ((priorityTake f R π c).card : ℚ)) ≤ 36 * (1-(3/4)^R.card) := by
  have h₁ : (𝔼 π, 𝔼 c, ((priorityTake f R π c).card : ℚ)) ≤
      𝔼 π : Equiv.Perm (Sym2 V), (1/2 - halfPow (earlier π f R).card / 2) := by
    apply expect_le_expect
    intro π _
    rw [← Credits.halfPow_succ]
    refine le_trans ?_ (longTake_bound hf he (T := earlier π f R) (fun _ ht => D _ (mem_filter.mp ht).1))
    apply expect_le_expect
    intro c _
    by_cases h₁ : longTake f (earlier π f R) c <;> simp [priorityTake,h₁]
  rw [expect_sub_distrib,Fintype.expect_const,← expect_div,rank_mean R hne] at h₁
  linarith only [h₁,Credits.priority_product R.card]

/-- Pay the common edge when A,J are both active. When only A
is active its red is bought. All other outcomes use the ticket. -/
def oneShort (e a r p q : Sym2 V) (c : V → Bool) : Finset (Sym2 V) :=
  if act e a c then
    {if p = e ∧ act p q c then e else r}
  else ∅

namespace Giant
variable (A : C.Giant S f e m a r i)
    (U : C.SideBase S f p q d l) (hl : l ∉ extended G F)
    (X : C.RegularIndex) (P : X.Plans)
include A

theorem oneShort_mean (p q : Sym2 V) :
    116 * (𝔼 c, ((oneShort e a r p q c).card : ℚ)) = 29 := by
  have hh : (𝔼 c, ((oneShort e a r p q c).card : ℚ)) = mass (act e a) := by
    apply expect_congr rfl
    intro c _
    by_cases h : act e a c <;> simp [oneShort,h,bit]
  rw [hh,Tuza.Requests.activation A.triangle]
  norm_num

include U hl in
theorem oneShort_hits (c : V → Bool) (ha : act e a c) :
    ¬ Disjoint {e,a,r} (oneShort e a r p q c) ∧
    (act p q c → ¬ Disjoint {p,q,l} (oneShort e a r p q c)) := by
  have hp : p = e ∨ l = r := by
    have h₁ := U.edge
    rw [A.face,mem_insert,mem_insert,mem_singleton] at h₁
    rcases h₁.resolve_left U.other with he|rfl
    · exact .inl he
    exact .inr (A.shares _ (U.exterior hl).2)
  rcases hp with rfl|hl'
  · by_cases h₁ : act p q c <;> simp [oneShort,ha,h₁]
  by_cases h₁ : p = e ∧ act p q c
  · obtain ⟨rfl,h₁⟩ := h₁
    simp [oneShort,ha,h₁]
  rw [oneShort,ite_eq_left ha,ite_eq_right h₁,hl']
  simp

include h hinj U hl

/-- Unpaid tests use one shared random order on the actual edges.
Paid slots, unshared enabled neighbors and the original K are separate. -/
theorem priority_price (D : C.Tests f R) (hne : f ∉ R) (paid : ℕ)
    (hs : R.card + paid ≤ C.longSlots f r d l) {ticket : ℚ} (ht : ticket ≤ 15/2) :
    22 + 116 * (𝔼 c, ((oneShort e a r p q c).card : ℚ)) + ticket +
      72 * (𝔼 π, 𝔼 c, ((priorityTake f R π c).card : ℚ)) +
      5 * (paid + (X.enabledUnshared P S f r l).card : ℚ) + 1 ≤ 86 := by
  have he := triangle_subset_edges G ((h.feasible.valid _ A.single).subset (mem_singleton_self _)) A.first
  have H := A.unshared_price h hinj U hl X P _ paid hs (by omega)
    (success := (3/4)^R.card) (by simp)
  linarith only [A.oneShort_mean p q, ht, priorityTake_price h.feasible he D hne,H]

omit hinj U hl in
theorem requested_price (p q : Sym2 V) {ticket : ℚ} (ht : ticket ≤ 15/2) :
    116 * (𝔼 c, ((oneShort e a r p q c).card : ℚ)) + ticket +
      116 * mass (crossing f) ≤ 86 + 17/2 := by
  have he := triangle_subset_edges G ((h.feasible.valid _ A.single).subset (mem_singleton_self _)) A.first
  have hf : mass (crossing f) = 1/2 := by
    rw [← Cut.edge_half he false]
    apply expect_congr rfl
    intro c _
    cases hh : Cut.same c f <;> simp [crossing,bit,hh]
  linarith only [A.oneShort_mean p q,ht,hf]
end Giant
end
end Tuza.ColorPlan
