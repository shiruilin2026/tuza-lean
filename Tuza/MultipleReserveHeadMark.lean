import Tuza.MultipleReserveHeadParts

/-! # All retained incidences on the long demand use one marked block -/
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

theorem reserved_marked_long (ht : t ∈ extended G F) :
    K.OfferedPart (fun coin T => coin = false ∧
      ∃ k, C.Incidence S T f k ∧ ¬C.Dispensable S T) (77/4) 0 := by
  obtain ⟨q,hq⟩ := C.tag_of_red J.red
  obtain ⟨i,hi,rfl,hm⟩ := hq.resolve_left fun h => h.1 ht
  have ht' : C.Tag t (C.extra i) := .inr ⟨i,hi,rfl,hm⟩
  have tagged {T k} (I : C.Incidence S T f k) (hd : ¬C.Dispensable S T) {q}
      (hqr : C.Tag q k) : q ∈ C.zone i := by
    obtain rfl := A.retained_match h hinj H J I hd ht'
    rw [zone,ite_eq_left hi]
    rcases hqr with ⟨hn,rfl⟩|⟨j,hj,he,hj'⟩
    · exact (hn (C.block_subset_extended hi (mem_insert_self _ _))).elim
    obtain rfl := C.injective hi hj he
    exact hj'
  by_cases hc : ∃ T k, C.Incidence S T f k ∧ ¬C.Dispensable S T
  case neg =>
    exact ⟨fun _ _ _ => ∅,by norm_num [markBill],fun _ => .const _,
      fun _ _ _ _ _ _ ⟨_,k,I,hd⟩ => hc ⟨_,k,I,hd⟩⟩
  obtain ⟨T,k,I,hd⟩ := hc
  have hm' : 1/16 ≤ mass (fun c => crossing f c ∧ C.Balanced i c) := by
    obtain ⟨ht,_,_,_,p,_,q,_,hq,rfl⟩ := id I
    have hx := mark_chance (e := f) (i := (⟨i,hi⟩ : C.B)) (A := ∅)
      (by simp [Tests]) h.feasible ht (tagged I hd hq) (by simp)
    norm_num [Pass,halfPow] at hx
    refine hx.trans (expect_le_expect ?_)
    intro c _
    exact Credits.bit_le (fun hh => ⟨hh.1,hh.2.2⟩)
  let P := fun c => crossing f c ∧ ¬C.Balanced i c
  have hp := Tickets.partition (crossing f) (C.Balanced i)
  have hf := h.feasible.occupied_edges (IsFeasible.single_sub A.single A.first)
  rw [cross_price hf] at hp
  refine one (fun coin => if coin then fun _ => False else P) f ?_ (.const _) ?_
  · have hz : mass (fun _ : V → Bool => False) = 0 := by norm_num [mass]
    simp only [P,Bool.false_eq_true,↓reduceIte,hz]
    linarith only [hp,hm']
  rintro _ σ c T hu ⟨rfl,k,I,hd⟩
  obtain ⟨hc,q,hq,hr,hs⟩ := I.unpaid hu
  refine ⟨I.demand_mem,hc,fun hh => ?_⟩
  have hz := tagged I hd (I.key_of_red h.feasible hq hr)
  exact hu ⟨q,hq,.inr (K.paid σ ⟨i,hi⟩ hz (triangle_subset_edges G I.1 hq) hs (.inr (.inr hh)))⟩

end ThirdGrowth
end
end Tuza.ColorPlan
