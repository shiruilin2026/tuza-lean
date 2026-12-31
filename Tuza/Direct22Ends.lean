import Tuza.Direct22Description

/-! ## §22. The two single ends and the exterior edge of a contact -/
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

open Credits.Priority (key)
open Tuza.Requests (Offer)
variable {o o' : Offer} {t d k u l' n : Sym2 V}
    {i' : Fin (singleCount F)} {w : JointDraw V} {s : Coin V}
    {E : Finset (Fin (singleCount F))} {N : Edges V → Tuza.Requests.Neighbor}
    {W₀ : Wire X} {long : Fin (singleCount F) → Edges V → Prop}
    {v₀ : JointDraw V → Supply F}

structure Ends (X : C.RegularIndex) (T : Edges V) where
  i : Fin (singleCount F)
  j : Fin (singleCount F)
  f : Sym2 V
  g : Sym2 V
  r : Sym2 V
  join : C.PriorityJoin (X.entry i) (X.entry j) f g r
  eq : T = {f,g,r}

namespace Ends
variable (z y : Ends X T)
def flip : Ends X T := ⟨z.j,z.i,z.g,z.f,z.r,z.join.flip,z.eq.trans (insert_comm ..)⟩

theorem meet : ¬Disjoint T (X.entry z.i) :=
  not_disjoint_iff.mpr ⟨_,(congrArg (fun T => z.f ∈ T) z.eq).mpr (by simp),z.join.first⟩

theorem left (h : IsOptimal (triangles G) F) : C.Incidence (X.entry z.i) T z.f z.r := by
  have hh := z.join.incidence h.feasible
  rw [←z.eq] at hh
  exact hh

theorem right (h : IsOptimal (triangles G) F) : C.Incidence (X.entry z.j) T z.g z.r :=
  z.flip.left h

theorem ne (h : IsOptimal (triangles G) F) : z.i ≠ z.j :=
  fun he => (z.join.common h.feasible).ne (congrArg X.entry he)

theorem diff (h : IsOptimal (triangles G) F) : z.f ≠ z.g :=
  fun he => z.ne h (X.away h z.join.first (he.symm ▸ z.join.second))

theorem noRegular (h : IsOptimal (triangles G) F) (hj : z.j ∈ X.outsideSites) :
    ¬X.ToRegular z.i T := X.no_partner_regular h (z.left h) hj (z.ne h).symm z.flip.meet

theorem owner (h : IsOptimal (triangles G) F) (ht : ¬Disjoint T (X.entry i)) :
    i = z.i ∨ i = z.j := by
  by_cases he : i = z.i
  · exact .inl he
  exact .inr (X.other_unique h (z.left h) ht he z.flip.meet (z.ne h).symm)

theorem unique (h : IsOptimal (triangles G) F) (he : z.i = y.i) : z = y := by
  have hj : z.j = y.j := (y.owner h z.flip.meet).resolve_left (by rw [←he];exact (z.ne h).symm)
  have hf := X.join_right h y.join.flip (he ▸ z.join.first)
    (by rw [insert_comm,y.eq.symm.trans z.eq];simp)
  have hg := X.join_right h y.join (hj ▸ z.join.second) (by rw [y.eq.symm.trans z.eq];simp)
  have hr : z.r = y.r := by
    have hm : z.r ∈ ({y.f,y.g,y.r} : Edges V) := by rw [y.eq.symm.trans z.eq];simp
    rw [mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with hh|hh|hh
    · exact (z.join.outer (hh.symm ▸ mem_union_left _
        (IsFeasible.single_sub y.join.left y.join.first))).elim
    · exact (z.join.outer (hh.symm ▸ mem_union_left _
        (IsFeasible.single_sub y.join.right y.join.second))).elim
    exact hh
  cases z
  cases y
  simp only at he hj hf hg hr
  subst_vars
  rfl

end Ends

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
