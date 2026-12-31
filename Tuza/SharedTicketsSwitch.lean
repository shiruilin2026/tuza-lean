import Tuza.SharedTicketsLocal

/-! # Local certificates for reciprocal switches

A single needs to authorize removal only during a simultaneous activation
of its short demand with its own base and the basic spoke. The optional
reserve condition is checked on the very same cut. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {S T : Finset (Sym2 V)}
    {a b x y z w : V} {t : Bool} {c : V → Bool}
    (h : IsOptimal (triangles G) F)

namespace TicketSheet
variable (A : C.TicketSheet J) (j : J) (i : C.release) (hv : IsFeasible (triangles G) F)

variable (U : A.Reserve) {e : Sym2 V} {X : Finset (Sym2 V)}

def trigger (U : A.Reserve) (j : J) (c : V → Bool) :=
  (A.row j).role = .both ∧ (A.row j).active c ∧
  (∃ f r, C.NamedSpoke (A.row j).demand f r ∧ Simultaneous c (A.row j).demand f) ∧
  ∀ v ∈ U.pool (A.row j).book, spin (A.b (A.row j).book) v (U.wanted (A.row j).book v) c

def cleared (U : A.Reserve) (X : Finset (Sym2 V)) (c : V → Bool) :=
  ∀ j, A.trigger U j c → (A.row j).demand ∈ X

/-- A hit that remains valid if any triggered local substitutions are made.
A demand affected by a switch is allowed to protect both of its contacts. -/
def stable (U : A.Reserve) (X : Finset (Sym2 V)) (c : V → Bool) (T : Finset (Sym2 V)) :=
  ∃ e ∈ T, e ∈ X ∧ ∀ j, A.trigger U j c → (A.row j).demand = e →
    T = (A.row j).contact ∨ C.BasicSpoke e T

theorem spare_bit (hs : (A.portfolio hv U i).switch c) {v : V} (hu : v ∈ U.pool i) :
    spin (A.b i) v (U.wanted i v) c := by
  have hn : ¬∃ j, A.slot j = (i,v) := by
    rintro ⟨j,hj⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hj
    have hm := A.member j
    have hp := hs.1.2.2.1
    have hz := not_nonempty_iff_eq_empty.mp hs.1.2.1
    have hh := card_eq_zero.mp hs.1.2.2.2.1.2.1
    have hf : (A.row j).a ∉ A.rangeAt (A.row j).book .both ∪ A.rangeAt (A.row j).book .light :=
      fun hh => disjoint_left.mp (U.fresh _) hh hu
    cases he : (A.row j).role <;> rw [he] at hm
    · exact hf (mem_union_left _ hm)
    · exact notMem_empty _ (hh ▸ (show (A.row j).a ∈ (A.portfolio hv U _).M from hm))
    · exact hf (mem_union_right _ hm)
    · exact notMem_empty _ (hp ▸ (show (A.row j).a ∈ (A.portfolio hv U _).I from hm))
    exact notMem_empty _ (hz ▸ (show (A.row j).a ∈ (A.portfolio hv U _).Z from hm))
  have ht := hs.2.2 v hu
  change spin (A.b i) v (A.read A.sign (fun p => U.wanted p.1 p.2) i v) c at ht
  rw [read,Function.extend_apply' _ _ _ hn] at ht
  exact ht

include h

theorem removed (he : e ∈ (A.register h.feasible U).remove c) :
    ∃ j, A.trigger U j c ∧ (A.row j).demand = e ∧
      (A.portfolio h.feasible U (A.row j).book).switch c := by
  obtain ⟨i,hs,a,ha,rfl⟩ := (A.register h.feasible U).removed he
  obtain ⟨j,rfl,hr,rfl⟩ := (A.belongs i (r := .both)).mp ha
  obtain ⟨_,hb,⟨f,r,H,hf,_⟩,_⟩ := (A.portfolio h.feasible U _).switched h hs ha
  have hd := A.demand j h.feasible
  have he := A.label j h.feasible
  refine ⟨j,⟨hr,?_,⟨f,r,?_,?_⟩,fun v hv => A.spare_bit _ h.feasible U hs hv⟩,hd.symm,hs⟩
  · rw [Nomination.active,he,← hd]
    exact hb
  · rwa [← hd]
  rwa [← hd]

theorem removable (ha : A.cleared U X c) : (A.register h.feasible U).remove c ⊆ X := by
  intro e he
  obtain ⟨j,hj,rfl,_⟩ := A.removed h U he
  exact ha j hj

theorem preserve (hp : A.stable U X c T) :
    ¬Disjoint T ((A.register h.feasible U).substitute X c) := by
  obtain ⟨e,he,hx,ha⟩ := hp
  by_cases hm : e ∈ (A.register h.feasible U).remove c
  case neg =>
    exact not_disjoint_iff.mpr ⟨e,he,mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hx,hm⟩))⟩
  obtain ⟨j,hj,rfl,hs⟩ := A.removed h U hm
  rcases ha j hj rfl with rfl|ht
  · have hu := A.member j
    rw [hj.1] at hu
    have hb := ((A.register h.feasible U).replacement h (A := X)
      (i := (A.row j).book) (a := (A.row j).a) hs hu).1
    rw [A.edge j h.feasible U] at hb
    exact not_disjoint_iff.mpr ⟨_,(A.row j).mem_base,hb⟩
  exact (A.register h.feasible U).preserves_spoke h hx ht

omit h in
theorem clear_plain (ha : ∀ j, (A.row j).role = .both → (A.row j).active c →
    ∀ f r, C.NamedSpoke (A.row j).demand f r → Simultaneous c (A.row j).demand f →
      (A.row j).demand ∈ X) : A.cleared U X c := by
  rintro j ⟨hj,hh,⟨f,r,H,hf⟩,_⟩
  exact ha j hj hh f r H hf

end TicketSheet


end
end Tuza.ColorPlan

