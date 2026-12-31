import Tuza.HeadEstimate

/-! # Separate heads and tails purchases for a multiple dispensable site -/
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

namespace BlockKit.OfferedPart

theorem long_heads (he : e ∈ C.blue) (hg : e ∈ G.edgeSet) :
    K.OfferedPart (fun coin T => coin = true ∧ e ∈ T) 36 2 := by
  refine one (fun coin => if coin then crossing e else fun _ => False) e ?_
    ((Cut.Reads.same e).map (· = false)) ?_
  · simp only [↓reduceIte,Bool.false_eq_true,cross_price hg]
    norm_num [mass]
  rintro _ σ c T hu ⟨rfl,ht⟩
  exact ⟨ht,Bool.eq_false_iff.mpr fun h' => hu ⟨e,ht,.inl ⟨he,h'⟩⟩⟩

theorem pair_heads (he : e ∈ C.blue) (ha : a ∈ C.blue) (hb : b ∈ C.blue)
    (ht : {e,a,r} ∈ triangles G) (hu : {e,b,s} ∈ triangles G)
    (hr : C.Red r) (hs : C.Red s) (hf : IsFeasible (triangles G) F) :
    K.OfferedPart (fun coin T => coin = true ∧ (T = {e,a,r} ∨ T = {e,b,s})) 27 8 := by
  refine one (fun coin => if coin then fun c => act e a c ∨ act e b c else fun _ => False) e ?_ ((act_local _ _).pair
    (act_local _ _) Or) ?_
  · have D : C.Tests e {a,b} := by
      intro p hp
      rw [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl
      · exact ⟨ha,_,hr,ht⟩
      exact ⟨hb,_,hs,hu⟩
    have hh := longTake_bound hf (triangle_subset_edges G ht (by simp : e ∈ _)) D
    have hh' : 1/8 ≤ halfPow (({a,b} : Finset _).card + 1) :=
      le_trans (by decide +kernel : (1/8 : ℚ) ≤ halfPow 3)
        (Credits.halfPow_anti (Nat.add_le_add_right card_le_two _))
    have hh'' : longTake e {a,b} = fun c => act e a c ∨ act e b c := by
      funext c
      simp [longTake,act]
    rw [hh''] at hh
    have hz : mass (fun _ : V → Bool => False) = 0 := by norm_num [mass]
    simp only [Bool.false_eq_true,↓reduceIte,hz]
    linarith only [hh,hh']
  rintro coin σ c T H ⟨rfl,rfl|rfl⟩
  · exact ⟨by simp,.inl (BlockKit.unpaid_act H he ha)⟩
  exact ⟨by simp,.inr (BlockKit.unpaid_act H he hb)⟩


include h in
theorem mark_one (ht : {e,a,r} ∈ triangles G) (he : e ∈ C.blue)
    (ha : a ∈ C.blue) (hm : r ∈ C.marks) :
    K.OfferedPart (fun _ T => T = {e,a,r}) (11/2) 0 := by
  let Y : C.MarkBuy := fun b σ c => if b then ∅ else K.payMark e a r (fun _ => True) σ c
  refine ⟨Y,?_,fun _ => .const _,?_⟩
  · simpa [Y,markBill] using K.grouped_mark h.feasible ht hm
  rintro (_|_) σ c T hu hd rfl
  · have hh : r ∉ K.buy false σ c := fun hh => hu ⟨r,by simp,.inr hh⟩
    exact disjoint_left.mp hd (by simp : e ∈ _)
      ((K.mark_hits (s := r) (P := fun _ => True) trivial (BlockKit.unpaid_act hu he ha)).resolve_left hh)
  exact hu ⟨r,by simp,.inr (K.paid_head h.feasible σ hm
    (Tuza.Requests.red_same ht c (BlockKit.unpaid_act hu he ha)))⟩

end BlockKit.OfferedPart
end
end Tuza.ColorPlan
