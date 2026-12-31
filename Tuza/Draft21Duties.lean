import Tuza.Draft21Settle

/-! §21. The family can be used as a component of the actual
pre-substitution duties, including the duties at both ends of a
basic contact. -/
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


variable {J I : Type*} [Fintype J] [Fintype I] {D : C.TicketSheet J}
    (S : D.Assembly I)
namespace Permissions
variable {A} {P : A.Permissions} {Y : Draw (ContactIndex V) → C.MarkBuy}
    {u : Draw (ContactIndex V) → C.MarkTally} {Q : X.Orders}
    {Z : C.MarkBuy} {s : Draw (ContactIndex V)}

def external (P : A.Permissions) (s : Draw (ContactIndex V)) (Q : X.Orders)
    (Z : C.MarkBuy) (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) : Prop :=
  ∀ i T, A.Boundary i T → ¬P.gate i T true s → ∀ σ c,
    ¬ K.secured true σ c T →
    D.safe (D.guard18 h hi) Z true σ c T ∨ (∃ a, T = (S.claim a).request) ∨
    (X.ToRegular i T ∧ X.fulfills i T Q true)

theorem safe_larger {Y : C.MarkBuy} {U : D.Reserve} {b : Bool} {σ : C.B → Fin 3}
    {c : V → Bool} (hu : Y b σ c ⊆ Z b σ c) (hy : D.safe U Y b σ c T) :
    D.safe U Z b σ c T := by
  cases b
  · exact fun hd => hy (hd.mono_right hu)
  obtain ⟨e,he,hx,hh⟩ := hy
  exact ⟨e,he,hu hx,hh⟩

include h hi in
theorem Settled.duties (H : P.Settled D (D.guard18 h hi) Y u)
    (hy : ∀ b σ c, Y s b σ c ⊆ Z b σ c) (he : P.external S s Q Z h hi)
    (ho : ∀ b σ c, ∀ i ∈ X.further, i ∉ B → ∀ T e k, C.Incidence (X.entry i) T e k →
      ¬ C.Dispensable (X.entry i) T → ¬ K.secured b σ c T →
      D.safe (D.guard18 h hi) Z b σ c T ∨
       (∃ j, T = (D.row j).contact ∧ (D.row j).required b c) ∨
       (∃ a, T = (S.claim a).request) ∨ (X.ToRegular i T ∧ X.fulfills i T Q b)) :
    Draft22.Duties X K S h hi Q Z := by
  intro b σ c i hx T e k I hd hn
  by_cases hb : i ∈ B
  case neg => exact ho b σ c i hx hb T e k I hd hn
  rcases H.protected_hits ⟨i,hb⟩ b σ c s T e k I (.inl hd) hn with
    hs|ht|⟨rfl,hb',hg⟩
  · exact .inl (safe_larger (hy b σ c) hs)
  · exact .inr (.inl ht)
  rcases he ⟨i,hb⟩ T hb' hg σ c hn with hs|hq
  · exact .inl hs
  exact .inr (.inr hq)

include h hi in
theorem Settled.basic (H : P.Settled D (D.guard18 h hi) Y u)
    (hy : ∀ b σ c, Y s b σ c ⊆ Z b σ c)
    (L : C.PriorityJoin (X.entry i) T e f r)
    (hne : T ≠ X.entry i) (b : Bool) (σ : C.B → Fin 3) (c : V → Bool)
    (hn : ¬ K.secured b σ c {e,f,r}) (hm : ¬ D.safe (D.guard18 h hi) Z b σ c {e,f,r}) :
    b = true ∧ A.Boundary i {e,f,r} ∧ ¬P.gate i {e,f,r} true s := by
  rcases H.protected_hits i b σ c s _ _ _ (L.incidence h.feasible) (.inr L.outer) hn with
    hs|⟨j,ht,_⟩|hh
  · exact (hm (safe_larger (hy b σ c) hs)).elim
  · have hf := (D.row j).own_demand h.feasible L.right L.second
      (show f ∈ (D.row j).contact by rw [←ht]; simp)
    exact (hne ((D.row j).owner h.feasible L.right (hf ▸ L.second)
      L.left L.first (by rw [←ht]; simp))).elim
  exact hh

end Permissions
end DraftFamily
end
end Tuza.ColorPlan.RegularIndex
