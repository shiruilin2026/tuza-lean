import Tuza.ThirdDifferent
import Tuza.ThirdRetained

/-! # A two-pair policy when the short and third contacts use a common red -/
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
  {U : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}


open BlockKit.OfferedPart

namespace ThirdGrowth
variable (A : C.ThirdGrowth S f g m r) (H : C.SideBase S f m a d r)
    (J : C.SideBase S f g b l t)
include A h H J hinj

theorem shared_cost (Y : K.OfferedPart U P N)
    (hy : ∀ T k, C.Incidence S T f k → ¬ C.Dispensable S T → ∀ coin, U coin T)
    (hj : ∀ coin, U coin {g,b,t}) (hp : P ≤ 87/2) (hn : N ≤ 9) :
    K.DuoPlan S (fun _ _ => False) 0 := by
  obtain ⟨p,B⟩ := A.basic.primary
  have h2 := C.single_edge_blue h.feasible A.single A.second
  have h3 := C.single_edge_blue h.feasible A.single A.last
  have hne : ({g,p,r} : Edges V) ≠ {m,a,r} := by
    intro he
    have hm : g ∈ ({m,a,r} : Finset _) := by rw [← he]; simp
    rw [mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with hh|rfl|rfl
    · exact A.gm hh
    · exact H.contact.miss h.feasible A.single A.second rfl
    exact A.basic.1 (mem_union_left _ (IsFeasible.single_sub A.single A.second))
  have V' := common (K := K) B.triangle H.triangle hne h2 B.trial.blue h3 (H.call.blue h.feasible) false
  refine A.bill_third h H A.basic.1 ((Y.pair V').pair (heads B.triangle h2 B.trial.blue))
    (by norm_num; linarith) (by omega) ?_
  intro coin T e k I hd
  have ht := I.full
  rcases A.location h I.2.2.1 with rfl|rfl|rfl
  · exact .inl (.inl (.inl (hy _ _ I hd coin)))
  · by_cases hh : T ∈ C.basicTriangles e
    · obtain rfl := A.short_basic B hh
      cases coin
      · exact .inl (.inl (.inr ⟨.inl rfl,.inl rfl⟩))
      exact .inl (.inr ⟨rfl,rfl⟩)
    have ht' := mem_sdiff.mpr ⟨ht,hh⟩
    rw [A.one_short h hinj H A.basic.1 J,mem_singleton] at ht'
    exact .inl (.inl (.inl (ht'.symm ▸ hj coin)))
  rw [A.singleton h H,mem_singleton] at ht
  cases coin
  · exact .inl (.inl (.inr ⟨.inl rfl,.inr ht⟩))
  exact .inr ⟨rfl,ht⟩

theorem shared_outside_plan (K : C.BlockKit) (ho : t ∉ extended G F) :
    K.DuoPlan S (fun _ _ => False) 0 := by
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
    have Z := common (K := K) ht J.triangle hne h1 hp h2 (J.call.blue h.feasible) true
    refine A.shared_cost h hinj H J Z ?_ (fun _ => ⟨.inr rfl,.inr rfl⟩) (by norm_num) (by decide)
    intro T k I hd _
    obtain ⟨q,_,hT,rfl⟩ := A.retained_exterior h hinj H J ho I hd
    exact ⟨.inr rfl,.inl (contact_of_same_red hT ht rfl rfl)⟩
  have Z := (heads (K := K) J.triangle h2 (J.call.blue h.feasible)).pair
    (tails J.triangle h2 (J.call.blue h.feasible))
  refine A.shared_cost h hinj H J Z
    (fun T k I hd => (he ⟨_,_,I,hd⟩).elim) ?_ (by norm_num) (by decide)
  rintro (_|_)
  · exact .inr ⟨rfl,rfl⟩
  exact .inl ⟨rfl,rfl⟩

end ThirdGrowth
end
end Tuza.ColorPlan
