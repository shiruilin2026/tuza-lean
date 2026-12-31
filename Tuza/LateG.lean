import Tuza.LateI
import Tuza.LateRow

/-! # Long payments and the exception at G (§21)

On sole activation of the old long contact buy its exterior edge.
This also protects the short addition during the ticket exception.
When the second long contact is marked the block pays it on heads. -/
namespace Tuza.Requests
open Finset Sym2 Tickets ColorPlan
open Credits (bit halfPow)
open scoped BigOperators
noncomputable section
variable {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
  {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {e f g p q r t k l : Sym2 V} {S T : Finset (Sym2 V)}

/-- Activation on a demand with arbitrary full contacts, each tested
only if its partner edge crosses. -/
def anyAct (e : Sym2 V) (S : Finset (Sym2 V)) : Event V :=
  fun c => ∃ p ∈ S, act e p c

theorem demand_rate (h : IsFeasible (triangles G) F) (he : e ∈ G.edgeSet)
    (D : C.Tests e S) :
    mass (anyAct e S) ≤ (1 - halfPow S.card) / 2 := by
  have hp := partition (crossing e) (Pass e S)
  have h₁ : (fun c => crossing e c ∧ Pass e S c) = Pass e S := by
    ext c
    exact ⟨And.right, fun h => ⟨h.1, h⟩⟩
  have h₂ : (fun c => crossing e c ∧ ¬ Pass e S c) = anyAct e S := by
    ext c
    simp only [crossing, Pass, anyAct, act, Simultaneous]
    by_cases hc : Cut.same c e = false
    · simp [hc]
    simp [hc]
  rw [h₁, h₂, cross_price he] at hp
  have hh : halfPow (S.card + 1) ≤ mass (Pass e S) := D.chance h he
  rw [Credits.halfPow_succ] at hh
  linarith only [hp, hh]

theorem double_rate (h : IsFeasible (triangles G) F) (he : e ∈ G.edgeSet)
    (A : C.Trial e p) (B : C.Trial e q) :
    mass (fun c => act e p c ∨ act e q c) ≤ 3/8 := by
  have H : C.Tests e {p, q} := by
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact A
    exact B
  have hh := demand_rate h he H
  have hl := Credits.halfPow_anti (show ({p, q} : Finset _).card ≤ 2 from card_le_two)
  rw [show anyAct e {p, q} = (fun c => act e p c ∨ act e q c) by ext; simp [anyAct]] at hh
  rw [show halfPow 2 = 1 / 4 by decide +kernel] at hl
  linarith only [hh, hl]

def Gsecond (q e : Sym2 V) (marked : Bool) (coin : Bool) (c : V → Bool) :=
  (coin = false ∨ marked = false) ∧ act e q c

open Classical in
def Gpayment (I : Type*) (e p q t : Sym2 V) (marked : Bool) : Purchase I V :=
  fun coin _ c =>
    if Gsecond q e marked coin c then {e}
    else if act e p c then {t} else ∅

omit [DecidableEq V] [Fintype V] in
theorem Gpayment_bill (I : Type*) [DecidableEq I] [Fintype I]
    [DecidableEq V] [Fintype V] (e p q t : Sym2 V) (marked : Bool) :
    bill (Gpayment I e p q t marked) =
      72 * mass (fun c => act e p c ∨ Gsecond q e marked true c) +
      44 * mass (fun c => act e p c ∨ Gsecond q e marked false c) := by
  rw [← branch_charge I (fun b c => act e p c ∨ Gsecond q e marked b c)]
  unfold bill charge
  congr 1
  funext b s c
  by_cases hq : Gsecond q e marked b c <;> by_cases hp : act e p c <;>
    simp [Gpayment, hq, hp]

theorem Gcost (I : Type*) [DecidableEq I] [Fintype I]
    (h : IsFeasible (triangles G) F) (ht : {e, p, t} ∈ triangles G)
    (hp : p ∈ C.blue) (hr : C.Red t) (B : C.Trial e q) (marked : Bool) :
    bill (Gpayment I e p q t marked) ≤ if marked then 69/2 else 87/2 := by
  have hd := double_rate h (triangle_subset_edges G ht (by simp : e ∈ _)) ⟨hp, _, hr, ht⟩ B
  rw [Gpayment_bill]
  cases marked <;> simp [Gsecond] <;> linarith only [hd, activation ht]

omit [DecidableEq I] [Fintype I] in
theorem Gprotect (h : IsFeasible (triangles G) F) (K : C.BlockKit)
    (σ : C.B → Fin 3) (hq : {e, q, k} ∈ triangles G)
    (marked : Bool) (hm : marked = true → k ∈ C.marks)
    (coin : Bool) (s : Draw I) (c : V → Bool) :
    let B := K.buy coin σ c ∪ Gpayment I e p q t marked coin s c
    (act e p c → Hits B {e, p, t}) ∧ (act e q c → Hits B {e, q, k}) ∧
    (act e p c → ¬ act e q c → t ∈ B) := by
  dsimp only
  by_cases h₂ : Gsecond q e marked coin c
  · have he : e ∈ Gpayment I e p q t marked coin s c := by simp [Gpayment, h₂]
    exact ⟨fun _ => ⟨e, mem_union_right _ he, by simp⟩,
      fun _ => ⟨e, mem_union_right _ he, by simp⟩, fun _ hh => (hh h₂.2).elim⟩
  have ht (ha : act e p c) : t ∈ Gpayment I e p q t marked coin s c :=
    by simp [Gpayment, h₂, ha]
  refine ⟨fun ha => ⟨_, mem_union_right _ (ht ha), by simp⟩,
    fun ha => ?_, fun ha _ => mem_union_right _ (ht ha)⟩
  have hb : coin = true := Bool.eq_true_of_not_eq_false fun he => h₂ ⟨.inl he, ha⟩
  have hd : marked = true := Bool.eq_true_of_not_eq_false fun he => h₂ ⟨.inr he, ha⟩
  subst coin
  exact ⟨_, mem_union_left _ (K.paid_head h σ (hm hd) (red_same hq c ha)), by simp⟩

/-- Include a second long contact. The short addition has a mixed ticket,
and the two paired-red requests have net budget 28. -/
theorem G_with_ticket (I : Type*) [DecidableEq I] [Fintype I]
    (h : IsFeasible (triangles G) F) (ht : {e, p, t} ∈ triangles G)
    (hp : p ∈ C.blue) (hr : C.Red t) (B : C.Trial e q) (marked : Bool)
    (A : Purchase I V) (fee : ℚ) (ha : bill A + fee ≤ 28) :
    bill (fun b s c => Gpayment I e p q t marked b s c ∪ A b s c) +
      14 + fee ≤ 86 := by
  have hh := Gcost I h ht hp hr B marked
  split at hh <;> linarith only [hh, ha, bill_union (Gpayment I e p q t marked) A]

/-- No second long contact. The shared exterior edge of the short
addition and the old long demand now needs no ticket. -/
theorem G_without_ticket (ht : {e, p, t} ∈ triangles G) (hj : {f, q, t} ∈ triangles G)
    (hne : ({e, p, t} : Finset _) ≠ {f, q, t}) (A : Purchase I V) (fee : ℚ)
    (ha : bill A + fee ≤ 85 / 2) :
    bill (fun b s c => twoRed I e p f q t b s c ∪ A b s c) + fee ≤ 86 := by
  linarith only [ha, two_cost ht hj hne I, bill_union (twoRed I e p f q t) A]

theorem G_unpaired (hx : {f, p, r} ∈ triangles G) (hy : {g, q, r} ∈ triangles G)
    (N : Neighbor) (i : I) :
    bill (fun b s c => paired I f p r b s c ∪ direct (routine N) i g q r b s c) +
      (routine N).transfer ≤ 85/2 := by
  linarith only [paired_bill I hx, routine_bill hy N i,
    bill_union (paired I f p r) (direct (routine N) i g q r)]

theorem G_paired (I : Type*) [DecidableEq I] [Fintype I]
    (hx : {f, p, r} ∈ triangles G) (hy : {g, q, r} ∈ triangles G)
    (hne : ({f, p, r} : Finset _) ≠ {g, q, r}) :
    bill (twoRed I f p g q r) - 4 ≤ 85/2 := by
  linarith only [two_cost hx hy hne I]

end
end Tuza.Requests
