import Tuza.MultiplePool

/-! # Any number of additions on the short demand, with one long mark at most (§16) -/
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


namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}

open MultipleLengths
variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅)
include he A h hinj

theorem pooled_long (hy : 2 ≤ (C.exteriorBases s(u,x)).card) :
    X.PartialBill K P D L i (fun _ U => U ∈ C.basicTriangles s(v,x)) 28 := by
  obtain ⟨T,R,Y,Z,hl,H⟩ := list_payment h A.single (A.arms h).1 A.two
  have ht : T ∈ C.basicTriangles s(v,x) := by rw [hl]; simp
  have hr : R ∈ C.basicTriangles s(v,x) := by rw [hl]; simp
  rw [hl]
  exact X.both_pair h hinj K P D L H (by rw [he]; exact A.partners h ht)
    (by rw [he]; exact A.partners h hr) (by rw [←hl]; exact X.multiple_long h hinj he A hy)

include hg

theorem pooled_high (hy : 3 ≤ (C.exteriorBases s(u,x)).card) :
    X.MarkPageBill K P D L i (183/2) := by
  have hc := hy.trans (A.counts h hinj).2
  have hx : C.exteriorBases s(v,x) = ∅ := by
    exact eq_empty_of_forall_notMem fun T ht =>
      notMem_empty _ ((A.no_base h hinj hc) ▸ (mem_exteriorBases.mp ht).1)
  have hn : (C.fullTriangles s(v,x) \ C.basicTriangles s(v,x)).card ≤ 1 := by
    rw [card_sdiff_of_subset (C.basic_sub_full _),A.two]
    have := (A.few hc).2
    omega
  obtain ⟨hf,he',_⟩ := A.arms h
  obtain ⟨Y,hY,hq⟩ := K.single_mark_tail h A.single hf hx hn
  obtain ⟨Z,hz,_,hZ⟩ := BlockKit.OfferedPart.blue (K := K)
    (C.single_edge_blue h.feasible A.single he')
    (h.feasible.occupied_edges (IsFeasible.single_sub A.single he'))
  let M : C.MarkBuy := fun b σ c => if b then ∅ else Y c σ
  have hm : markBill (C := C) M ≤ 11/2 := by simpa [markBill,M] using hq
  refine X.finish_bill K P D L (TicketSite.nil C (X.entry_single i))
    (fun j => (notMem_empty _ j.property).elim) (fun b σ c => Z b σ c ∪ M b σ c)
    (X.pooled_long h hinj K P D L he A (by omega)) ?_ ?_
  · intro b σ c T e k I hd hu ha
    have hh := I
    rw [he] at hh
    rcases where_paid hg hh with rfl|rfl
    · exact (hZ b σ c T hu (ha.mono_right subset_union_left) I.demand_mem).elim
    right
    cases b
    · exact by_contra fun ht => hY c σ T _ k hh ⟨rfl,ht⟩ hu (ha.mono_right subset_union_right)
    exact I.basic ((I.at_outer h.feasible hu).1.resolve_right
      (fun H => notMem_empty _ (hx ▸ I.option H)))
  rw [TicketSite.nil_fee]
  have hp := (Rat.cast_le (K := ℝ)).mpr ((MarkBuy.union_bound (C := C) Z M).trans
    (add_le_add hz hm))
  push_cast at hp ⊢
  linarith only [hp]

end RegularIndex
end
end Tuza.ColorPlan
