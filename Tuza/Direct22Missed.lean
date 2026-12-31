import Tuza.Direct22Pool

/-! ## §22. The contacts left after all substitutions

An unpaid contact must have been omitted at every relevant incidence,
including its other single when both are in the later lists. -/
namespace Tuza.ColorPlan.RegularIndex.Direct22
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 (Coin)
open MultipleRow (Head16 chance16 trigger16 billed16 heads16 total16 price16 triggered16)
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T R W : Edges V}
    {f g m a p e l r : Sym2 V} {X : C.RegularIndex}
    {i : Fin (singleCount F)} {K : C.BlockKit}
    {J : Type j} [Fintype J] {A : C.TicketSheet J} {D : A.Reserve}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {U : C.MarkBuy}


open Draft14 Draft14.Direct20 Draft19
namespace Groups
variable {h : IsOptimal (triangles G) F} {hi : C.DistinctInputs}
    {P : X.Plans} {D₀ : Direct20.Policy X} {L : Groups X} {R₀ : Direct20.Book D₀ h K P}
    {O : L.other → Omission V} {q : L.other → ℝ}

variable (L : Groups X) (O : L.other → Omission V)
    (N : Edges V → Tuza.Requests.Neighbor)

def N₀ (i : L.primes) := N (L.batch.request i)
def N₁ (i : L.gz) := N (L.front i).firstT
def N₂ (i : L.gz) := N (L.front i).secondT

def missed19 (w : JointDraw V) (s : Coin V) (b : Bool) (S T : Edges V) :=
  (∃ i : L.other, i.val = S ∧ O i w s b T) ∨
  (∃ i : L.primes, i.val = S ∧ i ∈ L.batch.unmatched L.front ∧ T = L.batch.request i ∧
    ¬ Batch.Setup.take19 (N T) T b s) ∨
  (∃ i : L.gz, i.val = S ∧ open19 L.front L.batch.requests (L.N₁ N) (L.N₂ N) i b s T)

def c4 (D₀ : Direct20.Policy X) :=
  ∀ (i : L.other) (a : C.scarceSites) p r e, D₀.Y.rate a = .C4 →
    C.PriorityJoin a.val i.val p e r → ¬ C.Dispensable i.val {p,e,r} →
    ∀ w s, O i w s true {p,e,r} → r ∈ D₀.Q a

variable {L O} {q : L.other → ℝ}
namespace List22
variable (B : List22 L K O q) (R₀ : Direct20.Book D₀ h K P)

variable (Z : L.batch.Setup h (B.site R₀))

theorem otherHeads (hi : C.DistinctInputs) (hc : L.c4 O D₀)
    (w : JointDraw V) (s : Coin V) :
    Direct20.Book.OtherHeads (K := K) (D := D₀) Z hi (B.pre w s) := by
  intro i hn
  by_cases hm : i.val ∈ L.other
  case neg =>
    intro j hj
    rw [B.other R₀ i hn hm] at hj
    contradiction
  let d : L.other := ⟨_,hm⟩
  have he : B.site R₀ i = (B.row d).site := B.stored R₀ d
  rw [he]
  intro j hj a p r hr H hd σ c hu
  rcases (B.row d).cover Z.A (Z.A.guard18 h hi) Z.separate (B.listed R₀ Z d)
    w s true σ c _ (B.sub d) _ _ _ (partner H h.feasible) (.inl hd) hu
    ((B.row d).light j hj _ a.property _ _ H w s σ c) with ht|ht
  · exact .inl ht.route
  exact .inr (.inr (hc d a p r _ hr H hd w s ht))

theorem missed (A₀ : Z.Affected D₀.Y D₀.Q) {w : JointDraw V} {s : Coin V}
    (hm : i ∈ Draft14.late X) (I : C.Incidence (X.entry i) T e r)
    (hd : ¬ C.Dispensable (X.entry i) T ∨ r ∉ extended G F)
    (hn : ¬K.secured b σ c T) (hp : Disjoint T (B.post w s b σ c))
    (ha : A₀.missing19 (L.N₀ N) L.front (L.N₁ N) (L.N₂ N) hi (B.pre w s) b σ c s T) :
    L.missed19 O N w s b (X.entry i) T := by
  rcases mem_union.mp ((L.late_only i).mp hm) with hj|hj
  · let j : L.primes := ⟨_,hj⟩
    obtain ⟨hl,hT,ht⟩ := ha.2.2.2.1 j e r I
    have hq : j ∈ L.batch.unmatched L.front := @Finset.sdiff_subset _ (Classical.decEq _) _ _ _ hl
    exact .inr (.inl ⟨j,rfl,hq,hT,by rw [hT] at ht ⊢; exact ht⟩)
  rcases mem_union.mp hj with hj|hj
  case inr =>
    exact .inr (.inr ⟨⟨_,hj⟩,rfl,ha.2.2.1 ⟨_,hj⟩ e r I⟩)
  rcases mem_union.mp hj with hj|hj
  · let j : L.other := ⟨_,hj⟩
    rcases (B.row j).cover Z.A (Z.A.guard18 h hi) Z.separate (B.listed R₀ Z j)
      w s b σ c _ (B.sub j) T e r I hd hn (hp.mono_right (B.sub' j)) with ht|ht
    · exact (ha.1 ht.route).elim
    exact .inl ⟨j,rfl,ht⟩
  obtain ⟨u,hu⟩ := B.group_due R₀ ⟨_,hj⟩ T b c
    (B.cover b σ c ⟨_,hj⟩ T e r I hn (hp.mono_right subset_union_right))
  exact (ha.2.1 u hu).elim

end List22
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
