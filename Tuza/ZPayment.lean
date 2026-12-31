import Tuza.ZGeometry

/-! # From a remaining fan Z to the two-request pricing rules (§§14, 19)
An incidence not bought by the local rule has the specified complementary
request on the same exterior red. The index is arbitrary so the draws can
also be shared with the other requesters. -/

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
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

variable {I : Type*} [DecidableEq I] [Fintype I]

/-- The one-pair case takes the paired contact first. A fan may be
flipped to attain this order. -/
inductive ZPolicy (I : Type*)
  | none (N M : Tuza.Requests.Neighbor) (i j : I)
  | one (N : Tuza.Requests.Neighbor) (i : I)
  | both

namespace ZPolicy

def transfer : ZPolicy I → ℚ
  | .none N M _ _ => (routine N).transfer + (routine M).transfer
  | .one N _ => (Tuza.Requests.remaining N).transfer - 43/4
  | .both => -20

def left : ZPolicy I → Bool → Draw I → Prop
  | .none N _ i _, coin, s => (routine N).policy.granted coin (s i)
  | _, _, _ => True

def right : ZPolicy I → Bool → Draw I → Prop
  | .none _ M _ j, coin, s => (routine M).policy.granted coin (s j)
  | .one N i, coin, s => (Tuza.Requests.remaining N).policy.granted coin (s i)
  | .both, _, _ => True

def short (e p g q r : Sym2 V) : ZPolicy I → Purchase I V
  | .none N M i j => fun coin s c =>
      Tuza.Requests.direct (routine N) i e p r coin s c ∪ Tuza.Requests.direct (routine M) j g q r coin s c
  | .one N i => oneRed N i e p g q r
  | .both => twoRed I e p g q r

variable (P : ZPolicy I)

theorem short_price (ht : {e,p,r} ∈ triangles G) (hu : {g,q,r} ∈ triangles G)
    (hn : ({e,p,r} : Finset _) ≠ {g,q,r}) :
    Tuza.Requests.bill (short e p g q r P) + P.transfer ≤ 28 := by
  cases P with
  | none N M i j =>
    rw [transfer,← add_assoc]
    exact neither_cost ht hu N M i j
  | one N i =>
    rw [short,transfer]
    linarith only [one_budget ht hu hn N i]
  | both =>
    rw [short,transfer]
    linarith only [two_cost ht hu hn I]

omit [DecidableEq I] [Fintype I] [Fintype V] in
theorem short_hit {c : V → Bool} {coin : Bool} {s : Draw I}
    (ha : (P.left coin s ∧ act e p c) ∨ (P.right coin s ∧ act g q c)) :
    r ∈ short e p g q r P coin s c := by
  cases P with
  | none N M i j =>
    rcases ha with h|h
    · exact mem_union_left _ (mem_buy h)
    exact mem_union_right _ (mem_buy h)
  | one N i =>
    rcases ha with h|⟨h₁,h₂⟩
    · exact mem_buy (.inl h.2)
    by_cases hh : act e p c
    · exact mem_buy (.inl hh)
    exact mem_buy (.inr ⟨h₁,h₂,hh⟩)
  | both => exact mem_buy (ha.imp And.right And.right)

def payment (o x y u : V) (coin : Bool) (s : Draw I) (c : V → Bool) : Finset (Sym2 V) :=
  long I s(x,y) coin s c ∪ short s(o,x) s(x,u) s(o,y) s(y,u) s(o,u) P coin s c

end ZPolicy

namespace ClassZ
variable (A : C.ClassZ o x y u) (P : ZPolicy I)
include A h

theorem bill_Z :
    Tuza.Requests.bill (P.payment o x y u) + P.transfer ≤ 86 := by
  have hn := tri_distinct ((h.feasible.valid _ A.single).subset (mem_singleton_self _))
  exact short_budget hn.2.1.symm _ _ (P.short_price (A.primary h).triangle
    (A.flip.primary h).triangle (A.distinct h))

omit [DecidableEq I] [Fintype I] in
theorem missed_Z {K : C.BlockKit} {coin : Bool} {c : V → Bool} {σ} {s : Draw I}
    (H : C.Incidence (tri o x y) T e k) (hu : ¬ K.secured coin σ c T)
    (hd : Disjoint T (P.payment o x y u coin s c)) :
    e ≠ s(x,y) ∧ ∃ U f, C.PriorityJoin (tri o x y) U e f s(o,u) ∧ T = {e,f,s(o,u)} ∧
      act e f c ∧ ((e = s(o,x) ∧ ¬ P.left coin s) ∨ (e = s(o,y) ∧ ¬ P.right coin s)) := by
  have hn := tri_distinct ((h.feasible.valid _ A.single).subset (mem_singleton_self _))
  rcases A.lengths.contact_cases h A.single H with ⟨rfl,rfl⟩|rfl|⟨rfl,rfl⟩
  · obtain ⟨U,hU,hp⟩ := A.left
    have ha := BlockKit.unpaid_act hu H.2.2.2.1 (A.primary h).trial.blue
    refine ⟨by rw [ne_eq,Sym2.eq_iff]; grind only,_,_,A.request h hU hp,rfl,ha,.inl ⟨rfl,?_⟩⟩
    exact fun hh => disjoint_left.mp hd (by simp : s(o,u) ∈ _)
      (mem_union_right _ (P.short_hit (.inl ⟨hh,ha⟩)))
  · have hm : s(x,y) ∈ T := by obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := H; simp
    exact False.elim (disjoint_left.mp hd hm (mem_union_left _ (mem_buy (H.unpaid hu).1)))
  obtain ⟨U,hU,hp⟩ := A.right
  have ha := BlockKit.unpaid_act hu H.2.2.2.1 (A.flip.primary h).trial.blue
  have J := A.flip.request h hU hp
  rw [tri_swap_last] at J
  refine ⟨by rw [ne_eq,Sym2.eq_iff]; grind only,_,_,J,rfl,ha,.inr ⟨rfl,?_⟩⟩
  exact fun hh => disjoint_left.mp hd (by simp : s(o,u) ∈ _)
    (mem_union_right _ (P.short_hit (.inr ⟨hh,ha⟩)))

include hinj in
theorem payment_Z (K : C.BlockKit) :
    ∃ B : Purchase I V, Tuza.Requests.bill B + P.transfer ≤ 86 ∧
      ∀ coin σ s c T e k, C.Incidence (tri o x y) T e k → ¬ K.secured coin σ c T →
        Disjoint T (B coin s c) → ∃ U f,
          C.PriorityJoin (tri o x y) U e f s(o,u) ∧ T = {e,f,s(o,u)} ∧
          ¬C.FacesY f ∧ ¬C.Dispensable U T ∧ act e f c ∧
          ((e = s(o,x) ∧ ¬P.left coin s) ∨ (e = s(o,y) ∧ ¬P.right coin s)) := by
  refine ⟨_,A.bill_Z h P,?_⟩
  intro coin σ s c T e k H hu hd
  obtain ⟨hne,U,f,J,rfl,ha,hp⟩ := A.missed_Z h P H hu hd
  obtain ⟨_,hy,hd'⟩ := A.opposite h hinj J hne
  exact ⟨_,_,J,rfl,hy,hd',ha,hp⟩

end ClassZ
end
end Tuza.ColorPlan
