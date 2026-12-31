import Tuza.Graph
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

/-!
# The basic random cut

A uniform Boolean coloring of the vertices buys noncrossing edges of `O`,
all of `A`, crossing edges of `L`, and noncrossing edges of `R`. Purchase
sets are unions of actual graph edges. No disjointness assumptions on the
four lists are needed.
-/

namespace Tuza
open Finset Sym2
open scoped BigOperators
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {O A L R : Finset (Sym2 V)}

namespace Cut

/-- A noncrossing unordered pair. -/
def same (x : V → Bool) : Sym2 V → Bool :=
  Sym2.lift ⟨fun a b => x a == x b, fun _ _ => Bool.beq_comm⟩

omit [DecidableEq V] [Fintype V] in
@[simp] lemma same_mk (x : V → Bool) (a b : V) : same x s(a,b) = (x a == x b) := rfl

lemma noncrossing {T : Finset (Sym2 V)} (ht : T ∈ triangles G) (x : V → Bool) :
    ∃ e ∈ T, same x e = true := by
  obtain ⟨a,b,c,_,_,_,rfl⟩ := (mem_triangles G).mp ht
  have h : x a = x b ∨ x b = x c ∨ x c = x a := by
    cases x a <;> cases x b <;> cases x c <;> decide
  rcases h with h|h|h
  · exact ⟨s(a,b), by simp [tri], by simp [h]⟩
  · exact ⟨s(b,c), by simp [tri], by simp [h]⟩
  · exact ⟨s(c,a), by simp [tri], by simp [h]⟩

/-- Discard nonedges before testing a list. -/
def prune (G : SimpleGraph V) (S : Finset (Sym2 V)) : Finset (Sym2 V) := by
  classical
  exact S.filter fun e => e ∈ G.edgeSet

omit [DecidableEq V] [Fintype V] in
@[simp] lemma mem_prune {e : Sym2 V} {S : Finset (Sym2 V)} :
    e ∈ prune G S ↔ e ∈ S ∧ e ∈ G.edgeSet := by
  classical
  simp [prune]

omit [DecidableEq V] [Fintype V] in
lemma prune_card (G : SimpleGraph V) (S : Finset (Sym2 V)) :
    (prune G S).card ≤ S.card := card_le_card fun _ h => (mem_prune.mp h).1

def select (G : SimpleGraph V) (x : V → Bool) (S : Finset (Sym2 V)) (b : Bool) :
    Finset (Sym2 V) := (prune G S).filter fun e => same x e = b

/-- All of `A` is paid up front, so the first random list can omit `A`. -/
def purchase (G : SimpleGraph V) (O A L R : Finset (Sym2 V)) (x : V → Bool) :
    Finset (Sym2 V) :=
  prune G A ∪ select G x (O \ A) true ∪ select G x L false ∪ select G x R true

omit [Fintype V] in
lemma mem_purchase {e : Sym2 V} (he : e ∈ G.edgeSet) (x : V → Bool) :
    e ∈ purchase G O A L R x ↔
      e ∈ A ∨ (e ∈ O ∧ same x e = true) ∨ (e ∈ L ∧ same x e = false) ∨
        (e ∈ R ∧ same x e = true) := by
  by_cases ha : e ∈ A <;> simp [purchase, select, he, ha]

omit [Fintype V] in
lemma purchase_edges (G : SimpleGraph V) (O A L R : Finset (Sym2 V)) (x : V → Bool) :
    (purchase G O A L R x : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  simp only [purchase, select, mem_coe, mem_union, mem_filter, mem_prune] at he
  tauto

/-- Each triangle is already hit, has all three edges in `O`, or has two
edges there with an extra purchase when they both cross. -/
def Pattern (G : SimpleGraph V) (O A L R : Finset (Sym2 V)) : Prop :=
  ∀ T ∈ triangles G, ¬ Disjoint T A ∨ T ⊆ O ∨
    (∃ e ∈ O, ∃ f ∈ O, ∃ r, e ≠ f ∧ T = {e,f,r} ∧ (e ∈ L ∨ f ∈ L ∨ r ∈ R))

lemma covers (h : Pattern G O A L R) (x : V → Bool) :
    IsCover (triangles G) (purchase G O A L R x) := by
  intro T ht
  have hm (e : Sym2 V) (he : e ∈ T) :=
    mem_purchase (O := O) (A := A) (L := L) (R := R) (triangle_subset_edges G ht he) x
  obtain ⟨u, hu, hx⟩ := noncrossing ht x
  rcases h T ht with hA|hO|⟨e,he,f,hf,r,_,heq,hpay⟩
  · obtain ⟨v,hv,hva⟩ := not_disjoint_iff.mp hA
    exact ⟨v,hv,(hm v hv).mpr (.inl hva)⟩
  · exact ⟨u,hu,(hm u hu).mpr (.inr (.inl ⟨hO hu, hx⟩))⟩
  · have het : e ∈ T := by simp [heq]
    have hft : f ∈ T := by simp [heq]
    cases hec : same x e with
    | true => exact ⟨e,het,(hm e het).mpr (.inr (.inl ⟨he, hec⟩))⟩
    | false =>
      cases hfc : same x f with
      | true => exact ⟨f,hft,(hm f hft).mpr (.inr (.inl ⟨hf, hfc⟩))⟩
      | false =>
        rcases hpay with hL | hL | hR
        · exact ⟨e,het,(hm e het).mpr (.inr (.inr (.inl ⟨hL,hec⟩)))⟩
        · exact ⟨f,hft,(hm f hft).mpr (.inr (.inr (.inl ⟨hL,hfc⟩)))⟩
        · have hur : u = r := by
            simp only [heq, mem_insert, mem_singleton] at hu
            rcases hu with rfl|rfl|h
            · simp [hec] at hx
            · simp [hfc] at hx
            · exact h
          exact ⟨u,hu,(hm u hu).mpr (.inr (.inr (.inr ⟨hur.symm ▸ hR,hx⟩)))⟩

lemma triangleCover (h : Pattern G O A L R) (x : V → Bool) :
    TriangleCover G (purchase G O A L R x) :=
  ⟨purchase_edges _ _ _ _ _ _, (isCover_iff G _).mp (covers h x)⟩

private def toggle (v : V) (x : V → Bool) : V → Bool :=
  fun w => if w = v then !x w else x w

omit [Fintype V] in
private lemma toggle_involutive (v : V) : Function.Involutive (toggle v) := by
  intro x
  ext w
  by_cases h : w = v <;> simp [toggle, h]

/-- Flipping one endpoint exchanges the two possible crossing indicators. -/
lemma edge_half {e : Sym2 V} (he : e ∈ G.edgeSet) (b : Bool) :
    (𝔼 x : V → Bool, if same x e = b then (1 : ℚ) else 0) = 1 / 2 := by
  induction e using Sym2.ind with | h u v =>
  have hne := (show G.Adj u v from he).ne.symm
  let f (x : V → Bool) : ℚ := if same x s(u,v) = b then 1 else 0
  have heq : (𝔼 x, f (toggle u x)) = 𝔼 x, f x :=
    Fintype.expect_bijective _ (toggle_involutive u).bijective _ _ fun _ => rfl
  have hsum : (𝔼 x, f (toggle u x)) + (𝔼 x, f x) = 1 := by
    rw [← expect_add_distrib, ← Fintype.expect_const (ι := V → Bool) (1 : ℚ)]
    apply expect_congr rfl
    intro x _
    have hpair (a d c : Bool) : ((!a) == d) = c ↔ (a == d) ≠ c := by
      cases a <;> cases d <;> cases c <;> decide
    by_cases h : (x u == x v) = b <;> simp [f, toggle, hne, hpair, h]
  change (𝔼 x, f x) = 1 / 2
  linarith

lemma select_mean (G : SimpleGraph V) (S : Finset (Sym2 V)) (b : Bool) :
    (𝔼 x : V → Bool, ((select G x S b).card : ℚ)) = (prune G S).card / (2 : ℚ) := by
  simp only [select, ← sum_boole, expect_sum_comm]
  rw [sum_congr rfl (fun e he => edge_half (mem_prune.mp he).2 b)]
  simp [div_eq_mul_inv]

/-- Expected cost of the actual union, allowing overlaps between the lists. -/
lemma mean_bound (G : SimpleGraph V) (O A L R : Finset (Sym2 V)) :
    (𝔼 x, ((purchase G O A L R x).card : ℚ)) ≤
      ((O.card + A.card + (A \ O).card + L.card + R.card : ℕ) : ℚ) / 2 := by
  have hpoint (x : V → Bool) :
      ((purchase G O A L R x).card : ℚ) ≤
        (prune G A).card + ((select G x (O \ A) true).card : ℚ) +
        (select G x L false).card + (select G x R true).card := by
    unfold purchase
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
  refine (expect_le_expect (s := univ) (fun x _ => hpoint x)).trans ?_
  simp only [expect_add_distrib, Fintype.expect_const, select_mean, Nat.cast_add]
  have hp (S : Finset (Sym2 V)) : ((prune G S).card : ℚ) ≤ S.card :=
    Nat.cast_le.mpr (prune_card G S)
  have h : ((O \ A).card : ℚ) + A.card = (A \ O).card + (O.card : ℚ) := by
    exact_mod_cast (card_sdiff_add_card O A).trans
      (by rw [union_comm, card_sdiff_add_card])
  linarith only [hp A, hp (O \ A), hp L, hp R, h]

/-- Some coloring gives an actual graph cover within the stated budget. -/
theorem exists_cover (h : Pattern G O A L R) :
    ∃ x, TriangleCover G (purchase G O A L R x) ∧
      2 * (purchase G O A L R x).card ≤ O.card + A.card + (A \ O).card + L.card + R.card := by
  obtain ⟨x, _, hx⟩ := exists_le_of_expect_le univ_nonempty (mean_bound G O A L R)
  refine ⟨x, triangleCover h x, ?_⟩
  rw [le_div_iff₀ (by norm_num), mul_comm] at hx
  exact_mod_cast hx

end Cut

/-- Basic random-cut estimate. -/
theorem cut_bound (h : ∀ T ∈ triangles G, ¬ Disjoint T A ∨ T ⊆ O ∨
    (∃ e ∈ O, ∃ f ∈ O, ∃ r, e ≠ f ∧ T = {e,f,r} ∧ (e ∈ L ∨ f ∈ L ∨ r ∈ R))) :
    2 * coveringNumber G ≤ O.card + A.card + (A \ O).card + L.card + R.card := by
  obtain ⟨x, _, hx⟩ := Cut.exists_cover h
  exact (Nat.mul_le_mul_left 2 (Cut.covers h x).tau_le).trans hx

end
end Tuza
