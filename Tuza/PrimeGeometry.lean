import Tuza.PrimeRule
import Tuza.ThirdCombined

/-! # The two ways that a short single partner and a released base can meet -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests
open scoped Classical
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o u v w x y z : V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
    {U : Finset (Edges V)} {P : C.TicketSite S}

open Credits (halfPow)


namespace ThirdGrowth

variable (A : C.ThirdGrowth S e f g r) (B : C.Primary f p r)
include h A B

theorem same_rule (hp : SinglePartner F S {f,p,r})
    (hg : C.fullTriangles g = ∅) (hb : (C.baseTriangles f).card ≤ 1)
    (J : C.SideBase S e f q d t) (ho : t ∉ extended G F) :
    C.PrimeRule S {f,p,r} {f,q,t} e f f := by
  have H : C.OnlySingles S f := by
    intro T ht
    rwa [A.short_basic B ht]
  have hl : C.LightEligible S {f,q,t} :=
    ⟨f,A.second,mem_exteriorBases.mpr ⟨J.member,t,by simp,ho⟩,H.free h.feasible A.single A.second⟩
  have HJ : C.Trial f q := ⟨J.call.blue h.feasible,t,J.red,J.triangle⟩
  have hm : Matched (act f p) (act f q) := by
    refine ⟨Tuza.Requests.activation B.triangle,Tuza.Requests.activation J.triangle,?_⟩
    linarith only [Tuza.Tickets.partition (act f p) (act f q),
      extra_act h.feasible HJ B.trial, Tuza.Requests.activation B.triangle]
  have hn : ({f,p,r} : Edges V) ≠ {f,q,t} := by
    intro he
    have ht : r ∈ ({f,q,t} : Edges V) := by rw [← he]; simp
    rw [mem_insert,mem_insert,mem_singleton] at ht
    have hs := C.red_out h.feasible (show C.Red r from .inl B.outer)
    rcases ht with hh|hh|hh
    · exact hs (hh.symm ▸ (mem_sdiff.mp (C.single_edge_blue h.feasible A.single A.second)).1)
    · exact hs (hh.symm ▸ (mem_sdiff.mp HJ.blue).1)
    subst t
    exact C.basic_not_base h A.single A.second A.basic
      ⟨_,_,_,J.call,.inl ⟨B.outer,rfl⟩,J.red,J.triangle⟩
  refine ⟨A.single,A.first,A.second,B.basic,hp,hl,
    ⟨_,_,hn,by simp,by simp,hm,?_⟩,?_⟩
  · intro K b σ c
    have hf := C.single_edge_blue h.feasible A.single A.second
    exact ⟨fun hu => BlockKit.unpaid_act hu hf B.trial.blue,
      fun hu => BlockKit.unpaid_act hu hf HJ.blue⟩
  intro T l k I
  rcases A.location h I.2.2.1 with rfl|rfl|rfl
  · exact .inl rfl
  · by_cases ht : T ∈ C.basicTriangles l
    · exact .inr (.inl (A.short_basic B ht))
    obtain ⟨_,_,_,D,rfl⟩ := A.actual_short (mem_sdiff.mpr ⟨I.full,ht⟩)
    exact .inr (.inr (card_le_one.mp hb _ D.member _ J.member))
  exact False.elim (notMem_empty T (hg ▸ I.full))

theorem common_rule (hp : SinglePartner F S {f,p,r})
    (hf : C.fullTriangles f ⊆ C.basicTriangles f) (J : C.SideBase S e g q d r) :
    C.PrimeRule S {f,p,r} {g,q,r} e f r := by
  have hn : ({f,p,r} : Edges V) ≠ {g,q,r} := by
    intro he
    have ht : g ∈ ({f,p,r} : Edges V) := by rw [he]; simp
    rw [mem_insert,mem_insert,mem_singleton] at ht
    rcases ht.resolve_left A.gm.symm with hh|hh
    · exact C.tagged_partner_out h.feasible A.single A.second B.triangle
        (a := r) (.inl ⟨B.outer,rfl⟩) (hh ▸ A.last)
    exact B.outer (mem_union_left _ (IsFeasible.single_sub A.single (hh ▸ A.last)))
  refine ⟨A.single,A.first,A.second,B.basic,hp,A.third_light J B.outer,
    ⟨_,_,hn,by simp,by simp,matched_red B.triangle J.triangle hn,?_⟩,?_⟩
  · intro K b σ c
    exact ⟨fun hu => BlockKit.unpaid_act hu (C.single_edge_blue h.feasible A.single A.second)
        B.trial.blue, fun hu => BlockKit.unpaid_act hu (C.single_edge_blue h.feasible A.single A.last)
        (J.call.blue h.feasible)⟩
  intro T l k I
  rcases A.location h I.2.2.1 with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inl (A.short_basic B (hf I.full)))
  exact .inr (.inr (mem_singleton.mp ((A.singleton h J) ▸ I.full)))

end ThirdGrowth
end
end Tuza.ColorPlan
