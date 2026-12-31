import Tuza.OrdinarySplit

/-! # Coordinating fair splits at both ends of a contact (§14) -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Tuza.Requests
variable {U : Finset (Fin (singleCount F))} {p : ℝ}

def splitSide (i : Fin (singleCount F)) (T : Edges V) : Bool :=
  decide (∃ j, j < i ∧ ¬Disjoint T (X.entry j))

def grants (i : Fin (singleCount F)) : Consent (ContactIndex V) V := splitRule (X.splitSide i)

def AdjacentSite (i : Fin (singleCount F)) (T : Edges V)
    (U : Finset (Fin (singleCount F))) : Prop :=
  ∃ j ∈ U, j ≠ i ∧ ¬ C.Dispensable (X.entry j) T ∧ ∃ e k, C.Incidence (X.entry j) T e k

def Agrees (U : Finset (Fin (singleCount F))) (i : Fin (singleCount F))
    (P : Purchase (ContactIndex V) V) : Prop :=
  ∀ (K : C.BlockKit) b σ c s T e k, C.Incidence (X.entry i) T e k →
    ¬C.Dispensable (X.entry i) T → ¬K.secured b σ c T → Disjoint T (P b s c) →
      X.AdjacentSite i T U ∧ X.grants i T b s

def CanShare (U : Finset (Fin (singleCount F))) (i : Fin (singleCount F)) (p : ℝ) : Prop :=
  ∃ P : Purchase (ContactIndex V) V, (Tuza.Requests.bill P : ℝ) ≤ p ∧ X.Agrees U i P

def Cooperates (U : Finset (Fin (singleCount F))) (i : Fin (singleCount F)) :=
  ∀ ⦃T e k⦄, C.Incidence (X.entry i) T e k → ¬C.Dispensable (X.entry i) T →
    SinglePartner F (X.entry i) T → X.AdjacentSite i T U

theorem incident_meets (H : C.Incidence (X.entry i) T e k) : ¬Disjoint T (X.entry i) := by
  obtain ⟨_,_,he,_,_,_,_,_,_,rfl⟩ := H
  exact not_disjoint_iff.mpr ⟨_,by simp,he⟩

include h

theorem other_unique (A : C.Incidence (X.entry i) T e k) (hj : ¬Disjoint T (X.entry j))
    (hn : j ≠ i) {l} (hl : ¬Disjoint T (X.entry l)) (hm : l ≠ i) : j = l := by
  obtain ⟨_,_,he,_,f,_,r,hr,_,rfl⟩ := A
  have hf {u} (hu : ¬Disjoint ({e,f,r} : Edges V) (X.entry u)) (hne : u ≠ i) :
      f ∈ X.entry u := by
    obtain ⟨b,hb,hbu⟩ := not_disjoint_iff.mp hu
    rw [mem_insert,mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl|rfl
    · exact False.elim (hne (X.away h hbu he))
    · exact hbu
    exact False.elim (C.red_out h.feasible hr
      (IsFeasible.single_sub (C.single_ordinary (X.entry_single u)) hbu))
  exact X.away h (hf hj hn) (hf hl hm)

theorem split_opposite (A : C.Incidence (X.entry i) T e k)
    (hj : ¬Disjoint T (X.entry j)) (hn : j ≠ i) :
    X.splitSide j T = !X.splitSide i T := by
  have hh : X.splitSide i T = decide (j < i) := by
    unfold splitSide
    by_cases hl : j < i
    · rw [decide_eq_true hl]
      exact decide_eq_true ⟨j,hl,hj⟩
    rw [decide_eq_false hl]
    apply decide_eq_false
    rintro ⟨l,h',hT⟩
    exact hl ((X.other_unique h A hj hn hT h'.ne).symm ▸ h')
  by_cases ht : i < j
  · have hs : X.splitSide j T = true :=
      decide_eq_true (show ∃ l, l < j ∧ ¬Disjoint T (X.entry l) from
        ⟨i,ht,X.incident_meets A⟩)
    simp [hs,hh,not_lt.mpr ht.le]
  have hji : j < i := by omega
  have hs : X.splitSide j T = false := by
    apply decide_eq_false
    rintro ⟨l,hl,hT⟩
    have heq := X.other_unique h A hj hn hT (hl.trans hji).ne
    exact hl.ne heq.symm
  simp [hs,hh,hji]

theorem share_designated (D : C.Designations (X.entry i)) (H : X.Cooperates U i) :
    X.CanShare U i 86 := by
  obtain ⟨P,hP,hc⟩ := D.split h (X.splitSide i)
  refine ⟨P,by exact_mod_cast hP,?_⟩
  intro K b σ c s T e k A hd hn hr
  obtain ⟨hp,hg⟩ := hc K b σ c s T e k A hn hr
  exact ⟨H A hd hp,hg⟩

end
end Tuza.ColorPlan.RegularIndex
