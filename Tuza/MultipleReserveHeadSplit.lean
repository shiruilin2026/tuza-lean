import Tuza.MultipleReserveHeadMark

/-! # Paying for the retained long contacts and the additional short base -/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open FullCut
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
  {U W : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}


open BlockKit.OfferedPart
namespace ThirdGrowth
variable (A : C.ThirdGrowth S f g m r) (H : C.SideBase S f m a d r)
    (J : C.SideBase S f g b l t) (B : C.Primary g p r)
include A h H J hinj

theorem reserved_exterior_long (ho : t ∉ extended G F) :
    K.OfferedPart (fun coin T => coin = false ∧
      ((∃ k, C.Incidence S T f k ∧ ¬C.Dispensable S T) ∨ T = {g,b,t})) (33/2) 8 := by
  have h1 := C.single_edge_blue h.feasible A.single A.first
  have h2 := C.single_edge_blue h.feasible A.single A.second
  by_cases he : ∃ T k, C.Incidence S T f k ∧ ¬ C.Dispensable S T
  · obtain ⟨T,k,I,hd⟩ := he
    obtain ⟨p,hp,ht,rfl⟩ := A.retained_exterior h hinj H J ho I hd
    have hne : ({f,p,t} : Edges V) ≠ {g,b,t} := by
      intro he
      have hm : f ∈ ({g,b,t} : Finset _) := by rw [← he]; simp
      rw [mem_insert,mem_insert,mem_singleton] at hm
      rcases hm with hh|rfl|rfl
      · exact A.fg hh
      · exact J.contact.miss h.feasible A.single A.first rfl
      exact ho (mem_union_left _ (IsFeasible.single_sub A.single A.first))
    obtain ⟨Y,hY,hc,hy⟩ := common (K := K) ht J.triangle hne h1 hp h2 (J.call.blue h.feasible) false
    refine ⟨Y,hY,hc,?_⟩
    rintro coin σ c T hu ha ⟨rfl,hh⟩
    refine hy false σ c T hu ha ⟨.inl rfl,hh.imp_left ?_⟩
    rintro ⟨k,I,hd⟩
    obtain ⟨q,_,hT,rfl⟩ := A.retained_exterior h hinj H J ho I hd
    exact contact_of_same_red hT ht rfl rfl
  obtain ⟨Y,hY,hc,hy⟩ := tails (K := K) J.triangle h2 (J.call.blue h.feasible)
  refine ⟨Y,hY.trans (by norm_num),fun σ => (hc σ).mono (by decide),?_⟩
  rintro coin σ c T hu ha ⟨rfl,hh⟩
  exact hy false σ c T hu ha ⟨rfl,hh.resolve_left fun hh => he ⟨_,hh⟩⟩

include B
theorem reserved_split (K : C.BlockKit) :
    ∃ N, K.OfferedPart (fun coin T =>
       (coin = false ∧ ∃ k, C.Incidence S T f k ∧ ¬C.Dispensable S T) ∨
       (coin = true ∧ T = {g,p,r}) ∨ T = {g,b,t}) (87/2) N := by
  have h2 := C.single_edge_blue h.feasible A.single A.second
  by_cases ht : t ∈ extended G F
  · have hm : t ∈ C.marks := J.red.resolve_left fun h => h ht
    obtain ⟨Y,hY,hc,hy⟩ := (A.reserved_marked_long (K := K) h hinj H J ht).pair
      ((heads B.triangle h2 B.trial.blue).pair (mark_one h J.triangle h2 (J.call.blue h.feasible) hm))
    exact ⟨_,Y,hY.trans (by norm_num),hc,hy⟩
  obtain ⟨Y,hY,hc,hy⟩ := (A.reserved_exterior_long (K := K) h hinj H J ht).pair
    (pair_heads h2 B.trial.blue (J.call.blue h.feasible)
      B.triangle J.triangle (.inl A.basic.1) J.red h.feasible)
  refine ⟨_,Y,hY.trans (by norm_num),hc,?_⟩
  rintro coin σ c T hu ha (⟨rfl,hh⟩|⟨rfl,rfl⟩|rfl)
  · exact hy false σ c T hu ha (.inl ⟨rfl,.inl hh⟩)
  · exact hy true σ c _ hu ha (.inr ⟨rfl,.inl rfl⟩)
  cases coin
  · exact hy false σ c _ hu ha (.inl ⟨rfl,.inr rfl⟩)
  exact hy true σ c _ hu ha (.inr ⟨rfl,.inr rfl⟩)

end ThirdGrowth
end
end Tuza.ColorPlan
