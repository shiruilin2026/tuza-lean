import Tuza.Direct20Book
import Tuza.Direct20Bids

/-! ## Section 20. Unmet duties at the priority sites

Treat the sole-recipient substitution and all light tickets pointwise.
Every unmet ordinary incidence and every unmet basic incidence is a
heads contact outside the priority family. Its precise red and order
conditions are retained. -/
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

namespace Policy
variable (D : Policy X)

def exceptions (A : Finset C.scarceSites) (b : Bool) (T : Edges V) :=
  ∀ i ∈ A, ∀ p q, C.Incidence i.val T p q →
    b = true ∧ p = D.Y.first i ∧ C.BasicKey p q ∧ q ∉ D.Q i

end Policy

namespace Book
variable {h} {D : Policy X} (R : Book D h K P)
    {a : C.scarceSites} {A : Finset C.scarceSites} {π : Order V}

theorem tail_hit (I : C.Incidence a.val T e k) (hd : ¬C.Dispensable a.val T ∨ C.BasicKey e k)
    (hn : ¬K.secured false σ c T) (hx : D.exceptions A false T) :
    ¬Disjoint T (R.buy A π false σ c) := by
  intro hg
  have ht : a ∉ A := fun hh => Bool.false_ne_true (hx a hh _ _ I).1
  have hu := hg.mono_right (R.B.batch.piece_sub A ht π σ).2
  exact hd.elim (fun hh => (R.B.rule a).payTail _ _ _ _ _ I hh hn hu)
    (fun hh => R.tails a _ _ _ _ _ I hh hn hu)

theorem heads (ha : D.permitted A) (I : C.Incidence a.val T e k)
    (hd : e = D.Y.first a → C.BasicKey e k → D.duty P a π T k)
    (hn : ¬K.secured true σ c T) (hx : D.exceptions A true T)
    (hl : ¬ (R.tickets a).Due T true c) : ¬Disjoint T (R.buy A π true σ c) := by
  by_cases ht : a ∈ A
  · obtain ⟨_,he,hk,hh⟩ := hx a ht _ _ I
    have hu := hd he hk
    rw [D.sole_duty (ha a ht)] at hu
    exact (hh hu).elim
  rcases (R.B.rule a).payHead π c σ _ _ _ I hd hn with hu|hu
  · exact not_disjoint_iff.mpr ⟨_,I.demand_mem,(R.B.batch.piece_sub A ht π σ).1 hu⟩
  exact (hl (R.due a σ c T hu hn)).elim

include hi in
theorem failed (ha : D.permitted A) (I : C.Incidence a.val T e k)
    (hd : ¬C.Dispensable a.val T ∨ C.BasicKey e k) (hn : ¬K.secured b σ c T)
    (hg : Disjoint T (R.buy A π b σ c)) (hl : ∀ i, ¬(R.tickets i).Due T b c)
    (hx : D.exceptions A b T) :
    b = true ∧ e = D.Y.first a ∧ k ∉ D.Q a ∧ ¬D.duty P a π T k ∧
    ∃ S f, S ∉ C.scarceSites ∧ C.PriorityJoin a.val S e f k ∧ T = {e,f,k} ∧
      ¬C.Dispensable S T := by
  cases b
  · exact (R.tail_hit I hd hn hx hg).elim
  have hu : ¬ (e = D.Y.first a → C.BasicKey e k → D.duty P a π T k) :=
    fun hh => R.heads ha I hh hn hx (hl a) hg
  push Not at hu
  obtain ⟨rfl,hb,hh⟩ := hu
  have hq : k ∉ D.Q a := fun hk => hh (ScarceRate.receives _ _ _ _ _ _ _ _ hk)
  obtain ⟨S,f,Z,rfl⟩ := (D.Y.row a).partner h (D.Y.face a) I hb hh
  have h₀ : ¬C.Dispensable S {D.Y.first a,f,k} := by
    rcases (D.Y.row a).stalled h hi (D.Y.face a) Z (D.Q a) _ π hh with h₁|h₁
    · exact fun h₂ => (Z.common h.feasible).ne (assign h hi Z.left Z.right h₁ h₂)
    exact h₁.1
  refine ⟨rfl,rfl,hq,hh,S,f,?_,Z,rfl,h₀⟩
  intro ht
  let j : C.scarceSites := ⟨S,ht⟩
  have hP : f = D.Y.first j :=
    by_contra fun he => (D.Y.face j).blank _ Z.second he _ (Z.flip.basic h.feasible)
  subst f
  have hc := (D.Y.internal h hi D.L D.M D.pre X P D.Q a j Z π).resolve_left hh
  have H' : C.Incidence j.val {D.Y.first a,D.Y.first j,k} (D.Y.first j) k := by
    rw [insert_comm]; exact Z.flip.incidence h.feasible
  exact R.heads ha H' (fun _ _ => hc) hn hx (hl j) hg

end Book
end
end Tuza.ColorPlan.RegularIndex.Draft14.Direct20
