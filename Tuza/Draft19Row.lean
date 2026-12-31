import Tuza.Draft19Sites

/-! ## A single row of the transfer calculation on the common draw -/
namespace Tuza.ColorPlan.Draft19
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f g k r : Sym2 V}

theorem expected_short (C : ColorPlan G F) (Y : Tuza.Requests.Purchase I V) :
    (𝔼 s, C.tallyWeight (fun b _ c => (Y b s c).card)) = (Tuza.Requests.bill Y : ℝ) := by
  unfold Tuza.Requests.bill price
  rw [branches (fun b => 𝔼 s, 𝔼 c, ((Y b s c).card : ℚ))]
  simp only [tallyWeight,Fintype.expect_const,expect_add_distrib,← mul_expect]
  simp [Fintype.expect_eq_sum_div_card]

namespace Front
variable (A : Front C S r) (D : Finset (Edges V)) (N M : Tuza.Requests.Neighbor)

def x := decide (A.firstT ∈ D)
def y := decide (A.secondT ∈ D)

def L := firstRule A.solo (A.x D) (A.y D) N
def R := secondRule A.solo (A.x D) (A.y D) M

def debit := send (A.L D N) + send (A.R D M)
def credit := firstCharge A.solo (A.x D) (A.y D) + secondCharge A.solo (A.x D) (A.y D)

def requested (T : Edges V) := T = A.firstT ∨ T = A.secondT

def residual (i j : I) (b : Bool) (s : Draw I) (T : Edges V) : Prop :=
  (T = A.firstT ∧ ¬own b (s i) (A.L D N)) ∨ (T = A.secondT ∧ ¬own b (s j) (A.R D M))

omit [DecidableEq I] [Fintype I] in
/-- If a payment is omitted here, it is not one of the D′ matches. Its
opposite is a genuine single partner and the complement is prescribed. -/
theorem residual_info {i j : I} {b : Bool} {s : Draw I}
    (hr : A.residual D N M i j b s T) :
    T ∉ D ∧ ∃ U d p, C.PriorityJoin S U d p r ∧ T = {d,p,r} := by
  rcases hr with ⟨rfl,hr⟩|⟨rfl,hr⟩
  · have hs : A.solo = false := by
      by_contra! hs
      exact hr (by simp [L,firstRule,Bool.eq_true_of_not_eq_false hs,own])
    obtain ⟨U,J⟩ := A.wantsLeft hs
    exact ⟨fun ht => hr (by simp [L,x,firstRule,ht,own]),U,_,_,J,rfl⟩
  obtain ⟨U,J⟩ := A.wantsRight
  exact ⟨fun ht => hr (by simp [R,y,secondRule,ht,own]),U,_,_,J,rfl⟩

theorem row (h : IsOptimal (triangles G) F) (i j : I) :
    ∃ (Y : Draw I → C.MarkBuy) (u : Draw I → C.MarkTally),
      (∀ s, C.MarkBound (Y s) (u s) 8 2) ∧
      (𝔼 s, C.tallyWeight (u s)) + A.ticket.fee + A.debit D N M ≤ 86 + (A.credit D : ℝ) ∧
      ∀ s (K : C.BlockKit) b σ c T, ¬K.secured b σ c T → Disjoint T (Y s b σ c) →
        (A.requested T → T ∉ D) ∧
        ∀ p q, C.Incidence S T p q → A.ticket.Due T b c ∨ A.residual D N M i j b s T := by
  obtain ⟨B,hB,hp,hb⟩ := short_payments A.first.triangle A.second.triangle
    (A.different h) A.solo (A.x D) (A.y D) N M i j
  let Z (s : Draw I) : C.MarkBuy := fun b _ => B b s
  let u (s : Draw I) : C.MarkTally := fun b σ c => (A.long b σ c).card + ((Z s b σ c).card : ℝ)
  let Y (s : Draw I) : C.MarkBuy := fun b σ c => A.long b σ c ∪ Z s b σ c
  refine ⟨Y,u,?_,?_,?_⟩
  · have hl := MarkBound.exact_size (C := C) (A := A.long) (fun σ => (A.reads σ).map Finset.card)
    intro s
    exact (hl.union (MarkBound.exact_size (A := Z s) (fun _ => (hB s).map Finset.card))).relax
      (by decide) (by norm_num)
  · have hh : Tuza.Requests.bill B + A.debit D N M ≤ allowed A.solo + A.credit D := hp
    have hq : markBill (C := C) A.long + Tuza.Requests.bill B + A.ticket.fee +
        A.debit D N M ≤ 86 + A.credit D := by
      linarith only [hh,A.cap]
    simp only [u,C.tally_add,expect_add_distrib,Fintype.expect_const,Z]
    rw [expected_short C B,C.tally_exact]
    exact_mod_cast hq
  intro s K b σ c T hn hd
  obtain ⟨hl,hs⟩ := disjoint_union_right.mp hd
  have hx (ht : T = A.firstT) (ha : act A.e A.f c) : ¬own b (s i) (A.L D N) :=
    fun ho => disjoint_left.mp hs (show r ∈ T by simp [ht,firstT]) (hb b s c (.inl ⟨ho,ha⟩))
  have hy (ht : T = A.secondT) (ha : act A.g A.k c) : ¬own b (s j) (A.R D M) :=
    fun ho => disjoint_left.mp hs (show r ∈ T by simp [ht,secondT]) (hb b s c (.inr ⟨ho,ha⟩))
  constructor
  · intro ht
    apply (A.residual_info D N M (i := i) (j := j) (b := b) (s := s) (T := T) ?_).1
    rcases ht with rfl|rfl
    · exact .inl ⟨rfl,hx rfl (BlockKit.unpaid_act hn
        (C.single_edge_blue h.feasible A.ticket.single A.left) A.first.trial.blue)⟩
    exact .inr ⟨rfl,hy rfl (BlockKit.unpaid_act hn
      (C.single_edge_blue h.feasible A.ticket.single A.right) A.second.trial.blue)⟩
  intro p q I
  rcases A.covers K b σ c T p q I hn hl with h|⟨ht,ha⟩|⟨ht,ha⟩
  · exact .inl h
  · exact .inr (.inl ⟨ht,hx ht ha⟩)
  exact .inr (.inr ⟨ht,hy ht ha⟩)

end Front
end
end Tuza.ColorPlan.Draft19
