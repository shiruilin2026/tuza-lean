import Tuza.RequestRules

/-! # Paired reds and collective requests (§19)

At Z and G the same red protects two short contacts. A second
purchase is suppressed whenever the first already bought the red. -/
namespace Tuza.Requests
open Finset Sym2 Tickets ColorPlan
open Credits (bit)
open scoped BigOperators
noncomputable section

variable {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
  {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {e f g l r m : Sym2 V} {a x : V}

def twoRed (I : Type*) (e f g l r : Sym2 V) : Purchase I V :=
  buy (fun _ _ c => act e f c ∨ act g l c) r

def oneRed (N : Neighbor) (i : I) (e f g l r : Sym2 V) : Purchase I V :=
  buy (fun b s c => act e f c ∨
    take (remaining N).policy i (fun w => act g l w ∧ ¬ act e f w) b s c) r

omit [DecidableEq I] [Fintype I] [Fintype V] in
theorem two_hits (b : Bool) (s : Draw I) (c : V → Bool)
    (ha : act e f c ∨ act g l c) :
    Hits (twoRed I e f g l r b s c) {e, f, r} ∧
    Hits (twoRed I e f g l r b s c) {g, l, r} := by
  have h : r ∈ twoRed I e f g l r b s c := mem_buy ha
  exact ⟨⟨r, h, by simp⟩, ⟨r, h, by simp⟩⟩

omit [DecidableEq I] [Fintype I] [Fintype V] in
theorem one_hits (N : Neighbor) (i : I) (b : Bool) (s : Draw I) (c : V → Bool) :
    (act e f c → Hits (oneRed N i e f g l r b s c) {e, f, r}) ∧
    (act g l c → Hits (oneRed N i e f g l r b s c ∪
      complementary (remaining N) i g l b s c) {g, l, r}) := by
  constructor
  · intro h
    exact ⟨r, mem_buy (.inl h), by simp⟩
  intro h
  by_cases ha : act e f c
  · exact ⟨r, mem_union_left _ (mem_buy (.inl ha)), by simp⟩
  by_cases hp : (remaining N).policy.granted b (s i)
  · exact ⟨r, mem_union_left _ (mem_buy (.inr ⟨hp, h, ha⟩)), by simp⟩
  exact ⟨l, mem_union_right _ (mem_buy ⟨hp, h⟩), by simp⟩

section
variable (ht : {e, f, r} ∈ triangles G) (hu : {g, l, r} ∈ triangles G)
include ht hu

theorem neither_cost (N M : Neighbor) (i j : I) :
    bill (fun b s c => direct (routine N) i e f r b s c ∪
      direct (routine M) j g l r b s c) + (routine N).transfer + (routine M).transfer ≤ 28 := by
  linarith only [bill_union (direct (routine N) i e f r) (direct (routine M) j g l r),
    routine_bill ht N i, routine_bill hu M j]

variable (hn : ({e, f, r} : Finset _) ≠ {g, l, r})
include hn

theorem two_cost (I : Type*) [DecidableEq I] [Fintype I] :
    bill (twoRed I e f g l r) - 2 * 10 = 47/2 := by
  rw [twoRed, bill_buy, charge_always]
  change 116 * mass (fun c => act e f c ∨ act g l c) - 2 * 10 = 47/2
  rw [either ht hu hn]
  norm_num

theorem one_cost (N : Neighbor) (i : I) :
    bill (oneRed N i e f g l r) - 43/4 + (remaining N).transfer =
      73/4 + (remaining N).policy.weight / 8 + (remaining N).transfer := by
  rw [oneRed, bill_buy, charge_disjoint (fun _ _ _ h h' => h'.2.2 h),
    charge_always, charge_take]
  change 116 * mass (act e f) + (remaining N).policy.weight *
    mass (fun w => act g l w ∧ ¬ act e f w) - 43/4 + _ = _
  rw [activation ht, sole hu ht hn.symm]
  ring

theorem one_budget (N : Neighbor) (i : I) :
    bill (oneRed N i e f g l r) - 43/4 + (remaining N).transfer ≤ 28 := by
  rw [one_cost ht hu hn]
  linarith only [remaining_bound N]

end

/-- A collective paired request is paid once for both requesters. -/
def paired (I : Type*) (e f r : Sym2 V) : Purchase I V :=
  buy (fun _ _ c => act e f c) r

theorem paired_bill (I : Type*) [DecidableEq I] [Fintype I]
    (ht : {e, f, r} ∈ triangles G) :
    bill (paired I e f r) = 29/2 + 29/2 := by
  rw [paired, bill_buy, charge_always]
  change 116 * mass (act e f) = _
  rw [activation ht]
  norm_num

/-- Marked J is protected by the block on heads. The separate
tails account may pay the short single edge on its activation. -/
def marked (i : I) (g l : Sym2 V) : Purchase I V :=
  buy (take .tails i (act g l)) g

omit [DecidableEq I] [Fintype I] in
theorem marked_hits (h : IsFeasible (triangles G) F) (K : C.BlockKit)
    (σ : C.B → Fin 3) (hu : {g, l, m} ∈ triangles G) (hm : m ∈ C.marks)
    (i : I) (b : Bool) (s : Draw I) (c : V → Bool) (hc : act g l c) :
    Hits (K.buy b σ c ∪ marked i g l b s c) {g, l, m} := by
  cases b
  · exact ⟨g, mem_union_right _ (mem_buy ⟨rfl, hc⟩), by simp⟩
  exact ⟨m, mem_union_left _ (K.paid_head h σ hm (red_same hu c hc)), by simp⟩

theorem marked_bill (hu : {g, l, m} ∈ triangles G) (i : I) :
    bill (marked i g l) = 11 := by
  rw [marked, bill_buy, charge_take]
  change Policy.tails.weight * mass (act g l) = _
  rw [activation hu]
  norm_num [Policy.tails, Policy.weight]

theorem collective_marked (ht : {e, f, r} ∈ triangles G) (hu : {g, l, m} ∈ triangles G)
    (i : I) : bill (paired I e f r) / 2 + bill (marked i g l) ≤ 28 := by
  rw [paired_bill I ht, marked_bill hu]
  norm_num

/-- The long crossing and any short account of net price at most 28. -/
theorem short_budget (hx : x ≠ a) (B : Purchase I V) (transfer : ℚ)
    (h : bill B + transfer ≤ 28) :
    bill (fun b s c => long I s(a,x) b s c ∪ B b s c) + transfer ≤ 86 := by
  linarith only [h, long_bill I hx, bill_union (long I s(a,x)) B]

end
end Tuza.Requests
