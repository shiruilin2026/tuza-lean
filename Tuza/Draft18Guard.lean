import Tuza.Draft18Double

/-! # The single extra bit used for the reciprocal exception

Choose the optional bit separately for every released base before the
draw. The choice is made on the sheet itself, and works on both
orientations of the base. All substitutions can therefore use one
fixed reserve simultaneously.
-/
namespace Tuza.ColorPlan.TicketSheet
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {u v : V} {i : C.release} {j k : J}
    {A : C.TicketSheet J} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

/-- A two-branch conditional user with its reciprocal present, at
a base with exactly two such users, and a shared-red third demand. -/
structure Extra18 (A : C.TicketSheet J) (i : C.release) (j : J) (u : V) : Prop where
  book : (A.row j).book = i
  both : (A.row j).role = .both
  count : (A.rangeAt i .both).card = 2
  other : (A.row j).y ∈ A.rangeAt i .both
  extra : (A.row j).doubled18 u

namespace Extra18
variable (E : A.Extra18 i j u)
include h E

theorem users :
    A.rangeAt i .both = {(A.row j).a,(A.row j).y} := by
  have hn := ((A.row j).probe (.inl E.both)).distinct h.feasible
  apply Eq.symm
  refine eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨?_,singleton_subset_iff.mpr E.other⟩) ?_
  · exact (A.belongs _).mpr ⟨j,E.book,E.both,rfl⟩
  rw [E.count,card_pair hn.2.2.symm]

theorem label : (A.row j).base = s(A.b i,A.x i) := by rw [A.label j h.feasible,E.book]

theorem off : A.b i ≠ u ∧ A.x i ≠ u := by
  obtain ⟨hb,hx,_⟩ := E.extra.away h
  rcases Sym2.eq_iff.mp (E.label h) with ⟨hf,hg⟩|⟨hf,hg⟩
  · exact ⟨hf ▸ hb.symm,hg ▸ hx.symm⟩
  exact ⟨hg ▸ hx.symm,hf ▸ hb.symm⟩

theorem fresh {r} (hu : u ∈ A.rangeAt i r) : False := by
  obtain ⟨k,hk,_,ha⟩ := (A.belongs _).mp hu
  exact E.extra.fresh h (M := A.row k) (by rw [E.label h,A.label k h.feasible,hk]) ha

include hi in
theorem unique (D : A.Extra18 i k v) : j = k ∧ u = v := by
  have hk : (A.row k).a ∈ A.rangeAt i .both :=
    (A.belongs _).mpr ⟨k,D.book,D.both,rfl⟩
  rw [E.users h,mem_insert,mem_singleton] at hk
  rcases hk with ha | ha
  · obtain rfl := A.at_pair k h.feasible (D.book.trans E.book.symm) ha
    exact ⟨rfl,E.extra.unique h D.extra⟩
  exact (E.extra.only h hi D.extra ((E.label h).trans (D.label h).symm) ha E.both D.both).elim

end Extra18

variable (A)

def extraBits18 (i : C.release) : Finset V :=
  univ.filter (fun u => ∃ j, A.Extra18 i j u)

def extraSign18 (i : C.release) (u : V) : Bool :=
  decide (∃ j, A.Extra18 i j u ∧ (A.row j).b = A.b i)

def guard18 (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) : A.Reserve where
  pool := A.extraBits18
  wanted := A.extraSign18
  offB i hu := by
    obtain ⟨j,E⟩ := (mem_filter.mp hu).2
    exact (E.off h).1 rfl
  offX i hu := by
    obtain ⟨j,E⟩ := (mem_filter.mp hu).2
    exact (E.off h).2 rfl
  fresh i := by
    refine disjoint_left.mpr ?_
    intro u hm hu
    obtain ⟨j,E⟩ := (mem_filter.mp hu).2
    rcases mem_union.mp hm with hw|hw <;> exact E.fresh h hw
  small i := by
    refine card_le_one.mpr ?_
    intro u hu v hv
    obtain ⟨j,E⟩ := (mem_filter.mp hu).2
    obtain ⟨k,D⟩ := (mem_filter.mp hv).2
    exact (E.unique h hi D).2

variable {A}
include h hi

theorem Extra18.wanted (E : A.Extra18 i j u) :
    (A.guard18 h hi).wanted i u = decide ((A.row j).b = A.b i) := by
  change A.extraSign18 i u = _
  unfold extraSign18
  congr 1
  apply propext
  exact ⟨by rintro ⟨k,D,hk⟩; obtain rfl := (E.unique h hi D).1; exact hk,
    fun hj => ⟨j,E,hj⟩⟩

theorem Extra18.inactive (E : A.Extra18 i j u) {c : V → Bool}
    (hc : (A.row j).active c)
    (hs : ∀ v ∈ (A.guard18 h hi).pool i,
      spin (A.b i) v ((A.guard18 h hi).wanted i v) c) :
    ¬ Simultaneous c s(u,(A.row j).b) s(u,(A.row j).y) := by
  have hb := hs u (mem_filter.mpr ⟨mem_univ _,j,E⟩)
  rw [E.wanted h hi] at hb
  have hn := ((A.row j).bits hc).1
  have he : c u = c (A.row j).b := by
    rcases Sym2.eq_iff.mp (E.label h) with ⟨hf,hg⟩|⟨hf,hg⟩
    · simpa [spin,hf] using hb
    have hd : (A.row j).b ≠ A.b i := fun ht => hn (congrArg c (ht.trans hg.symm))
    rw [spin,decide_eq_false hd,← hg] at hb
    cases h₁ : c (A.row j).b <;> cases h₂ : c (A.row j).x <;> cases h₃ : c u <;>
      simp [h₁,h₂,h₃] at hb hn ⊢
  intro hm
  have ha := hm.1
  simp [he] at ha

end
end Tuza.ColorPlan.TicketSheet
