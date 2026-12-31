import Tuza.Draft18Guard

/-! # Simultaneous exchanges on the original graph

The only heads obligations at a two-branch conditional nomination have
three alternatives. A reciprocal partner is impossible, the joint
activation already buys the short demand, or the double user employs
the short-spoke rule of Section 17. The last case is handled by the
extra bit chosen for the whole sheet.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {u v : V} {i : C.release} {j k : J}
    {A : C.TicketSheet J} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace Nomination

def twoUses18 (N : C.Nomination) (u : V) :=
  shortSpoke N.demand s(N.y,N.a) s(u,N.b) s(u,N.y) N.base s(N.b,N.y)

def local18 (N : C.Nomination) (X : C.MarkBuy) : Prop :=
  (¬ C.TicketUse N.x N.b N.y) ∨
  (∀ σ c, N.active c → Simultaneous c N.demand s(N.y,N.a) →
    N.demand ∈ X true σ c) ∨
  ∃ u, N.doubled18 u ∧ ∀ σ c, N.twoUses18 u c ⊆ X true σ c

end Nomination

namespace TicketSheet
variable (A) {c : V → Bool}

include h in
theorem reciprocal18 (hj : (A.row j).role = .both)
    (hy : (A.row j).y ∈ A.rangeAt (A.row j).book .both) :
    C.TicketUse (A.row j).x (A.row j).b (A.row j).y := by
  obtain ⟨k,hk,_,ha⟩ := (A.belongs _).mp hy
  have he : (A.row j).base = (A.row k).base := by rw [A.label j h.feasible,A.label k h.feasible,hk]
  have hh := (A.row k).use
  rw [ha] at hh
  rcases Sym2.eq_iff.mp he with ⟨hb,hx⟩|⟨hb,hx⟩
  · rw [← hb,← hx] at hh
    exact (((A.row j).probe (.inl hj)).not_same h hh).elim
  rwa [hb,hx]

include h hi

theorem switch18 (hj : (A.row j).role = .both)
    (hs : (A.portfolio h.feasible (A.guard18 h hi) (A.row j).book).switch c) :
    C.TicketUse (A.row j).x (A.row j).b (A.row j).y ∧
    (A.row j).active c ∧ Simultaneous c (A.row j).demand s((A.row j).y,(A.row j).a) ∧
    (∀ u, (A.row j).doubled18 u → ¬ Simultaneous c s(u,(A.row j).b) s(u,(A.row j).y)) := by
  let i := (A.row j).book
  let U := A.guard18 h hi
  let P := A.portfolio h.feasible U i
  have ha : (A.row j).a ∈ P.L := by
    have hu := A.member j
    rw [hj] at hu
    exact hu
  have ht : (A.data i).tip (A.row j).a = (A.row j).y := (A.seen j h.feasible).2.1
  obtain ⟨a,y,_,he,hf,hh⟩ := P.pair h hs
  have hy : (A.row j).y ∈ P.L := by
    rw [← ht]
    rw [hh] at ha ⊢
    rcases mem_insert.mp ha with hu|hu
    · rw [hu,he]; simp
    rw [mem_singleton.mp hu,hf]; simp
  have hb : P.B.Nonempty := card_pos.mp (by rw [show P.B.card = 1 from hs.1.2.2.2.1.2.2]; decide)
  obtain ⟨_,_,_,hsim,_⟩ := P.group.simultaneous h ha hy ht hb hs.2
  have hc : (A.row j).active c := by
    rw [Nomination.active,A.label j h.feasible,← A.demand j h.feasible]
    exact (P.switched h hs ha).2.1
  refine ⟨A.reciprocal18 h hj hy,hc,?_,?_⟩
  · rw [← A.demand j h.feasible]
    exact hsim
  intro u hu
  have E : A.Extra18 i j u := ⟨rfl,hj,hs.1.2.2.2.1.1,hy,hu⟩
  exact E.inactive h hi hc (fun _ hu => A.spare_bit i h.feasible U hs hu)

variable {X : C.MarkBuy}

theorem ready_guard18 (hx : ∀ j, (A.row j).role = .both → (A.row j).local18 X) :
    A.ready18 h.feasible (A.guard18 h hi) X := by
  intro σ c e he
  obtain ⟨j,hj,rfl,hs⟩ := A.removed h (A.guard18 h hi) he
  obtain ⟨hr,ha,hg,hh⟩ := A.switch18 h hi hj.1 hs
  rcases hx j hj.1 with hf|hf|⟨u,hu,hf⟩
  · exact (hf hr).elim
  · exact hf σ c ha hg
  apply hf σ c
  unfold Nomination.active at ha
  simp [Nomination.twoUses18,shortSpoke,Requests.act,hg,ha,hh u hu]

namespace Assembly
variable {A} {ι : Type*} [Fintype ι] (S : A.Assembly ι)
    {x : C.MarkTally} {d : ℕ} {n : ℝ}

/-- A common pre-draw choice of the extra tests suffices for the
local rules, with no additional global compatibility hypothesis on
the switches beyond uniqueness of the two-branch addition. -/
theorem simultaneous18 (hd : A.Separate)
    (hx : ∀ j, (A.row j).role = .both → (A.row j).local18 X)
    (hl : C.MarkBound X x d n) :
    ∃ Y t, S.Settled18 h (A.guard18 h hi) X x d n Y t :=
  S.actual18 (A.guard18 h hi) h (A.unique h.feasible _ hd) (A.ready_guard18 h hi hx) hl

end Assembly
end TicketSheet
end
end Tuza.ColorPlan
