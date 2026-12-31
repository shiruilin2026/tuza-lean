import Tuza.Direct17Short
import Tuza.Direct19All
import Tuza.Direct16Safe

/-! ## §22. How each row enters the common purchase

The edges at the single, exterior edges and edges at a scarce recipient
can all be used by a light buyer before the §18 replacements. Edges
unrelated to its light duty may be appended afterwards. This distinction
allows the proof to use the existing §21 list estimates verbatim. -/
namespace Tuza.ColorPlan.RegularIndex.Direct22
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 (Coin)
open MultipleRow (Head16 chance16 trigger16 billed16 heads16 total16 price16 triggered16)
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T R W : Edges V}
    {f g m a p e l r : Sym2 V} {X : C.RegularIndex}
    {i : Fin (singleCount F)} {K : C.BlockKit}
    {J : Type j} [Fintype J] {A : C.TicketSheet J} {D : A.Reserve}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {U : C.MarkBuy}


abbrev Omission (V : Type*) := JointDraw V → Coin V → Bool → Edges V → Prop

structure Listed (A : C.TicketSheet J) (B : C.TicketSite S) : Prop where
  here : ∀ j, ∃ k, A.row k = B.request j
  only : ∀ k, (A.row k).role = .both → (A.row k).demand ∈ S →
    ∃ j, A.row k = B.request j
  scarce : ∀ k, (A.row k).role = .both → ∀ Z ∈ C.scarceSites, (A.row k).demand ∉ Z

def fixed (C : ColorPlan G F) (S : Edges V) (e : Sym2 V) :=
  e ∈ S ∨ e ∉ extended G F ∨ ∃ Z ∈ C.scarceSites, e ∈ Z

structure Pay (K : C.BlockKit) (S : Edges V) (O : Omission V) (q : ℝ) where
  site : C.TicketSite S
  roles : ∀ j, (site.request j).role ≠ .prime
  pre : JointDraw V → Coin V → C.MarkBuy
  post : JointDraw V → Coin V → C.MarkBuy
  u : JointDraw V → Coin V → C.MarkTally
  z : JointDraw V → Coin V → C.MarkTally
  before : ∀ w s, C.MarkBound (pre w s) (u w s) 21 6
  after : ∀ w s, C.MarkBound (post w s) (z w s) 21 6
  cost : (𝔼 w, 𝔼 s, (C.tallyWeight (u w s) + C.tallyWeight (z w s))) + (site.fee : ℝ) ≤ q
  rule : ∀ w s (U : C.MarkBuy), (∀ σ c, pre w s true σ c ⊆ U true σ c) →
    ∀ j, (site.request j).role = .both → (site.request j).local18 U
  light : ∀ j, (site.request j).role = .light →
    ∀ Z ∈ C.scarceSites, ∀ p r, C.PriorityJoin Z S p (site.request j).demand r →
    ∀ w s σ c, Disjoint {p,(site.request j).demand,r} (post w s true σ c)
  cover : ∀ {J : Type j} [Fintype J] (A : C.TicketSheet J) (D : A.Reserve),
    A.Separate → Listed A site →
    ∀ w s b σ c (U : C.MarkBuy), pre w s b σ c ⊆ U b σ c →
      ∀ T e k, C.Incidence S T e k → (¬C.Dispensable S T ∨ k ∉ extended G F) →
        ¬K.secured b σ c T → Disjoint T (post w s b σ c) →
          A.Duty18 D U b σ c T ∨ O w s b T

variable {B : C.TicketSite S}
omit [Fintype J] in
theorem Listed.away (H : Listed A B) (hr : B.DuoRoles) :
    ∀ k, (A.row k).role = .both → (A.row k).demand ∉ S := by
  intro k hk hd
  obtain ⟨j,hj⟩ := H.only k hk hd
  rw [hj] at hk
  exact (hr.safe j).1 hk

theorem Listed.duty (H : Listed A B) (ht : B.Due T b c) : A.Duty18 D U b σ c T := by
  obtain ⟨i,rfl,hj⟩ := ht
  obtain ⟨k,hk⟩ := H.here i
  exact .inr ⟨k,by rw [hk],by rw [hk]; exact hj⟩

theorem Listed.fixed_hit (H : Listed A B) (hr : B.DuoRoles) (he : e ∈ T)
    (hy : e ∈ U b σ c) (hf : b = true → fixed C S e) :
    A.Duty18 D U b σ c T := by
  left
  cases b
  · exact not_disjoint_iff.mpr ⟨e,he,hy⟩
  refine ⟨e,he,hy,?_⟩
  intro k hk hd
  subst e
  rcases hf rfl with hh|hh|⟨Z,hZ,he⟩
  · exact (H.away hr k hk.1 hh).elim
  · obtain ⟨T,hT,he⟩ := (A.row k).single
    exact (hh (mem_union_left _ (IsFeasible.single_sub hT he))).elim
  exact (H.scarce k hk.1 Z hZ he).elim

end
end Tuza.ColorPlan.RegularIndex.Direct22
