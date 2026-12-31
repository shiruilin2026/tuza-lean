import Tuza.RequestDiscount
import Tuza.RequestRetained

/-! # The restricted ticket as one simultaneous rule (§19)

The D′ account has 28 after paying the long crossing. Each exceptional
base has one D′ use and one light use. If there is just one request
at a priority-C recipient, move its heads purchase into this ticket
along with the recipient's six-unit share. -/
namespace Tuza.Requests
open Finset Sym2 Tickets ColorPlan
open Credits (bit)
open scoped BigOperators
noncomputable section
variable {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
  {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {b x a y z : V}
  {e f r : Sym2 V} {side : Bool}

omit [DecidableEq I] [Fintype I] [Fintype V] in
theorem Duties.add {B : Finset (Sym2 V)} {coin : Bool} {c : V → Bool} {pay : Prop}
    (hd : Duties B b x a z e f r side coin c pay) (U : Finset (Sym2 V)) :
    Duties (U ∪ B) b x a z e f r side coin c pay :=
  ⟨fun h => (hd.1 h).right, fun h j => (hd.2.1 h j).right, fun h j => (hd.2.2 h j).right⟩

/-- The coinciding light tip can affect the price only in the
sole-request case at priority C or at a high individual tariff. -/
def needsE (N : Neighbor) :=
  N = .priorityC false ∨ ∃ n h, N = .individual n h ∧ 43 < n

def adjusted (N : Neighbor) : Rule :=
  if N = .priorityC false then ⟨.fullHead, -6⟩ else restricted N

theorem restricted_ticket (h : IsOptimal (triangles G) F) (D : C.ShortMixed b x a y e f r)
    (L : Light C b x z side) (hz : z ≠ a) (N : Neighbor) (i : I) (U : Purchase I V)
    (hu : z = y → needsE N → keep U a x y) :
    ∃ B : Purchase I V, bill B + (adjusted N).transfer ≤ 14 + 28 + 27/4 ∧
      ∀ coin s c, Duties (U coin s c ∪ B coin s c) b x a z e f r side coin c
        ((adjusted N).policy.granted coin (s i)) := by
  by_cases hy : z = y
  · subst z
    by_cases hn : N = .priorityC false
    · subst N
      have he := hu rfl (.inl rfl)
      refine ⟨revised b x a y e f side U .fullHead i, ?_,
        fun coin s c => (revised_hits h D L U he 72 (by decide) i coin s c).1⟩
      change bill (revised b x a y e f side U (.portion 72) i) + (-6) ≤ _
      linarith only [revised_bill h.feasible D L U 72 (by decide) i]
    unfold adjusted
    rw [ite_eq_right hn]
    rcases restricted_cases N with hc|rfl|hc|⟨k, hk, rfl, hd⟩
    · exact ⟨_, ordinary_budget h.feasible D L hz N i hc,
        fun coin s c => (ordinary_hits N i coin s c).add _⟩
    · obtain ⟨q, hq, hq'⟩ := D.common
      refine ⟨merged b x a y e f q r side .tails i, ?_,
        fun coin s c => (merged_hits hq hq' (by simp : r ∈ ({e, f, r} : Finset _))
          .tails i coin s c).add _⟩
      simpa [restricted, routine] using tails_budget h.feasible D L hz (r := r) q i
    · exact (hn hc).elim
    have he := hu rfl (.inr ⟨k, hk, rfl, hd⟩)
    have hk' : k ≤ 72 := by omega
    refine ⟨revised b x a y e f side U (.portion k hk') i, ?_,
      fun coin s c => (revised_hits h D L U he k hk' i coin s c).1⟩
    change bill _ + 0 ≤ _
    linarith only [revised_bill h.feasible D L U k hk' i, (show (k : ℚ) ≤ 48 by exact_mod_cast hk)]
  obtain ⟨B, hb, hh⟩ := fresh_budget h.feasible D L hz hy N i
  refine ⟨B, ?_, fun coin s c => ?_⟩
  · simpa [adjusted, apply_ite] using hb
  simpa [adjusted, apply_ite] using (hh coin s c).add (U coin s c)

/-- A concrete protected account for the light user's second basic
contact, paying its own demand on heads. If a more economical rule
already protects E, the preceding theorem uses that rule directly. -/
def ownE (I : Type*) (a x y : V) : Purchase I V :=
  buy (fun coin _ c => coin = true ∧ act s(a, y) s(x, y) c) s(x, y)

omit [DecidableEq I] [Fintype I] [Fintype V] in
theorem ownE_keeps (I : Type*) (a x y : V) : keep (ownE I a x y) a x y :=
  fun _ _ h => ⟨s(x, y), mem_buy ⟨rfl, h⟩, by simp⟩

theorem ownE_price (I : Type*) [DecidableEq I] [Fintype I] (h : IsOptimal (triangles G) F)
    (D : C.ShortMixed b x a y e f r) (L : Light C b x y side) : bill (ownE I a x y) = 18 := by
  obtain ⟨_, _, _, hp, H⟩ := D.coincident h (by
    unfold Light at L
    split at L
    · exact .inr L
    exact .inl L)
  have ht : {s(a, y), s(x, y), s(x, a)} ∈ triangles G := by
    rw [eq_swap (a := x) (b := y), ← tri]
    exact triangle_mem G (hp.adj h.feasible) (H.single.adj h.feasible).symm D.red.adj
  rw [ownE, bill_buy]
  unfold charge price
  simp only [Fintype.expect_const]
  rw [branches (fun coin => 𝔼 c, bit (coin = true ∧ act s(a, y) s(x, y) c))]
  have he : (𝔼 c, bit (act s(a, y) s(x, y) c)) = 1/4 := activation ht
  norm_num [he]

/-- The several-request C tariff already meets the reduced allowance. -/
theorem several_C (j : ℕ) (hj : 2 ≤ j) :
    36 + Credits.boundedNet 1 (adjusted (.priorityC true)).transfer j ≤ 83/2 :=
  (Credits.priority_C_many j).2 hj

/-- A nonduplicated assignment of the exceptional base charge and of
the request (for C this is the unique incoming request at that demand). -/
structure Ticket (C : ColorPlan G F) (I : Type*) where
  b : V
  x : V
  a : V
  y : V
  z : V
  e : Sym2 V
  f : Sym2 V
  r : Sym2 V
  side : Bool
  neighbor : Neighbor
  index : I
  mixed : C.ShortMixed b x a y e f r
  light : Light C b x z side
  fresh : z ≠ a

namespace Ticket
variable {J : Type*} [Fintype J]

def due (T : Ticket C I) (B : Finset (Sym2 V)) (coin : Bool) (s : Draw I) (c : V → Bool) :=
  Duties B T.b T.x T.a T.z T.e T.f T.r T.side coin c
    ((adjusted T.neighbor).policy.granted coin (s T.index))

/-- Union the replacement accounts while keeping the entire shared
account U. The savings need not come from independent events. -/
theorem all (h : IsOptimal (triangles G) F) (T : J → Ticket C I) (U : Purchase I V)
    (hu : ∀ j, (T j).z = (T j).y → needsE (T j).neighbor → keep U (T j).a (T j).x (T j).y) :
    ∃ B : Purchase I V,
      bill B ≤ bill U + ∑ j, (14 + 28 + 27/4 - (adjusted (T j).neighbor).transfer) ∧
      (∀ coin s c, U coin s c ⊆ B coin s c) ∧
      ∀ j coin s c, (T j).due (B coin s c) coin s c := by
  choose W hw hd using fun j => restricted_ticket h (T j).mixed (T j).light
    (T j).fresh (T j).neighbor (T j).index U (hu j)
  have hh := simultaneous univ W U (fun j => 14 + 28 + 27/4 - (adjusted (T j).neighbor).transfer)
    (fun j _ => le_sub_iff_add_le.mpr (hw j))
  refine ⟨_, hh.1, fun _ _ _ => subset_union_left, fun j coin s c => ?_⟩
  have ht := hd j coin s c
  have hm := hh.2 j (mem_univ j) coin s c
  exact ⟨fun h => hm _ (ht.1 h), fun h k => hm _ (ht.2.1 h k),
    fun h k => hm _ (ht.2.2 h k)⟩

end Ticket
end
end Tuza.Requests
