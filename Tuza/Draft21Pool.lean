import Tuza.Draft21Pay

/-! Sections 21 and 22. A simultaneous sum of the two-list payments.
Every contact between two selected sites is hit, even when only one
endpoint asks for a split. The residual obligations are listed with
their actual exterior endpoint and complementary event. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {T : Edges V} {e f r : Sym2 V} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
  {K : C.BlockKit} {X : C.RegularIndex} {B : Finset (Fin (singleCount F))}

namespace DraftFamily
variable (A : X.DraftFamily K B) {i j : B}


def Boundary (i : B) (T : Edges V) : Prop :=
  T ∈ (A.row i).requests ∧ ∃ j ∉ B, ∃ e p r,
    C.PriorityJoin (X.entry i) (X.entry j) e p r ∧ T = {e,p,r}

theorem no_outside (ht : A.Boundary i T) (hf : i.val ∈ B) :
    ∃ j ∉ B, j ≠ i.val ∧ ¬Disjoint T (X.entry j) := by
  obtain ⟨_,j,hj,e,p,r,J,rfl⟩ := ht
  exact ⟨j,hj,ne_of_mem_of_not_mem hf hj |>.symm,
    not_disjoint_iff.mpr ⟨_,by simp,J.second⟩⟩

def Fee : ℚ := ∑ i : B, (A.row i).ticket.fee

namespace Permissions
variable {A} (P : A.Permissions)

/-- One Section 21 family with pending base charges. The family
consumes its own light and conditional fees here, but the 14-unit
allowance per released base is left entirely to Section 18. -/
structure Aggregate (Y : Draw (ContactIndex V) → C.MarkBuy)
    (u : Draw (ContactIndex V) → C.MarkTally) : Prop where
  localCount : ∀ s, C.MarkBound (Y s) (u s) 21 (3 * B.card)
  cost : (𝔼 s, C.tallyWeight (u s)) + (↑A.Fee : ℝ) ≤ 86 * B.card
  retained : ∀ i s b σ c, (A.row i).pay b σ c ⊆ Y s b σ c
  paid : ∀ i, ∀ T ∈ (A.row i).requests, ∀ s σ c, P.gate i T true s →
    ¬K.secured true σ c T → ¬Disjoint T (Y s true σ c)
  remaining : ∀ i b σ c s T e k, C.Incidence (X.entry (i : B)) T e k →
    (¬ C.Dispensable (X.entry i) T ∨ k ∉ extended G F) →
    ¬K.secured b σ c T → Disjoint T (Y s b σ c) →
    (A.row i).ticket.Due T b c ∨
      (b = true ∧ A.Boundary i T ∧ ¬P.gate i T true s)

include h hi in
theorem aggregate : ∃ Y u, P.Aggregate Y u := by
  let R (i : B) := Classical.choice (P.receipt h i)
  let Y (s) := MarkBuy.pack (C := C) (fun i => (R i).bought s)
  let u (s) : C.MarkTally := fun b σ c => ∑ i, (R i).tally s b σ c
  have sub (i : B) s b σ c : (R i).bought s b σ c ⊆ Y s b σ c :=
    subset_biUnion_of_mem (fun j => (R j).bought s b σ c) (mem_univ i)
  have hkeep (i : B) s b σ c : (A.row i).pay b σ c ⊆ Y s b σ c :=
    ((R i).retained s b σ c).trans (sub i s b σ c)
  have hpay (i : B) T (ht : T ∈ (A.row i).requests) s σ c
      (hs : P.gate i T true s) (hn : ¬K.secured true σ c T) :
      ¬Disjoint T (Y s true σ c) := fun hd =>
    (R i).pays T ht s σ c hs hn (hd.mono_right (sub i s true σ c))
  refine ⟨Y,u,⟨?_,?_,hkeep,hpay,?_⟩⟩
  · intro s
    exact (MarkBound.pack (N := fun _ => 3) (fun i => (R i).bound s)).relax
      le_rfl (by simp [mul_comm])
  · have hm := sum_le_sum (s := univ) fun i _ => (R i).cost
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_comm _ (86:ℝ)] at hm
    simp only [u,C.tally_sum,expect_sum_comm,Fee,Rat.cast_sum]
    exact hm
  intro i b σ c s T e k I hd hn hs
  rcases (A.row i).protects b σ c T e k I hd hn (hs.mono_right (hkeep i s b σ c)) with
    H|⟨rfl,ht⟩
  · exact .inl H
  have hneg : ¬ P.gate i T true s := fun hh => hpay i T ht s σ c hh hn hs
  refine .inr ⟨rfl,⟨ht,?_⟩,hneg⟩
  have D := (A.row i).duties T ht
  obtain ⟨U,hU,hw,hm⟩ := D.duty.partner
  obtain ⟨j,rfl⟩ := (X.mem _).mp hU
  obtain ⟨e,p,r,J,rfl,_⟩ := D.duty.contact h hi (X.entry_single i) hU hw hm
  refine ⟨j,?_,e,p,r,J,rfl⟩
  intro hj
  let z : B := ⟨j,hj⟩
  have hz : z ≠ i := fun hh => hw (congrArg (fun i : B => X.entry i) hh)
  by_cases hu : ({e,p,r} : Edges V) ∈ (A.row z).requests
  · have hg : P.gate z {e,p,r} true s :=
      of_not_not (fun hno => hneg ((P.complementary h hi ht hz hu).mpr hno))
    exact hpay z _ hu s σ c hg hn hs
  have hy := (A.row z).paid_unquoted h.feasible J.flip hw.symm
    (b := true) (σ := σ) (c := c)
  rw [insert_comm p e] at hy
  exact hy hn (.inr hu) (hs.mono_right (hkeep z s true σ c))

variable {P} {Y : Draw (ContactIndex V) → C.MarkBuy} {u : Draw (ContactIndex V) → C.MarkTally}

/-- The ordinary tail obligation and the paid heads fraction are
independent of any decisions made at the exterior partner. -/
theorem Aggregate.basic (L : P.Aggregate Y u) (J : C.PriorityJoin (X.entry i) (X.entry j) e f r)
    (hne : j ≠ i) (s : Draw (ContactIndex V)) (b σ c)
    (hn : ¬K.secured b σ c {e,f,r}) (hf : IsFeasible (triangles G) F) :
    ¬Disjoint ({e,f,r} : Edges V) (Y s b σ c) := by
  intro hs
  rcases L.remaining i b σ c s _ _ _ (J.incidence hf) (.inr J.outer) hn hs with
    ⟨l,ht,_⟩|⟨_,hb,_⟩
  · have hm : f ∈ ((A.row i).ticket.request l).contact := by rw [←ht]; simp
    exact distinct hne (((A.row i).ticket.request l).owner hf J.left
      ((A.row i).ticket.demand l) J.right J.second hm).symm
  obtain ⟨k,hk,hki,hT⟩ := A.no_outside hb i.property
  have hm : ¬Disjoint ({e,f,r} : Edges V) (X.entry j) :=
    not_disjoint_iff.mpr ⟨_,by simp,J.second⟩
  have he : k = j.val := by
    obtain ⟨p,hp,ht⟩ := not_disjoint_iff.mp hT
    rw [mem_insert,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact False.elim (hki (X.entry.injective (singleton_injective
        (hf.owner (X.entry_single k) J.left (by simpa using ht) (by simpa using J.first)))))
    · exact X.entry.injective (singleton_injective
        (hf.owner (X.entry_single k) J.right (by simpa using ht) (by simpa using J.second)))
    exact False.elim (J.outer (mem_union_left _ (IsFeasible.single_sub (X.entry_single k) ht)))
  exact hk (he.symm ▸ j.property)

end Permissions
end DraftFamily
end
end Tuza.ColorPlan.RegularIndex
