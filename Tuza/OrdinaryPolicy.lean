import Tuza.PlainCorrection
import Tuza.Guard

/-! # A simultaneous policy for sites outside the regular program -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (K : C.BlockKit) {b : Bool} {c : V → Bool} {σ : C.B → Fin 3}

include h
theorem blue_unpaid (he : e ∈ C.blue) : e ∉ K.buy b σ c := by
  intro hh
  obtain ⟨j,_,hm⟩ := mem_biUnion.mp hh
  apply BlockKit.blue_out h.feasible j he
  rw [← K.edges]
  rw [Block.buy] at hm
  split at hm
  · exact (Cut.mem_prune.mp (mem_filter.mp hm).1).1
  have aux (B : Block V) (i : Fin 3) : B.opposite i ⊆ B.edges := by
    fin_cases i <;> simp [Block.opposite,Block.edges,insert_subset_iff]
  exact aux _ _ hm

theorem active_not_paid (W : C.CommonContact S T e f r)
    (he : Cut.same c e = false) (hf : Cut.same c f = false) (hr : r ∉ K.buy b σ c) :
    ¬ K.secured b σ c {e,f,r} := by
  have he' := C.single_edge_blue h.feasible W.first W.left
  have hf' := C.single_edge_blue h.feasible W.second W.right
  rintro ⟨x,hx,hp⟩
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact blue_unpaid h K he' (hp.resolve_left (by simp [he]))
  · exact blue_unpaid h K hf' (hp.resolve_left (by simp [hf]))
  exact C.red_out h.feasible W.red (mem_sdiff.mp (hp.resolve_right hr).1).1

def outsideSites := univ \ X.sites

def ordinaryExtra (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) : X.Extra :=
  fun _ _ _ => X.ordinaryPay h hi X.outsideSites

include hi
theorem ordinary_remainder (A : X.Orders) : X.Remainder K A (X.ordinaryExtra h hi) := by
  constructor
  · intro w π σ b c T ht hc hm hn
    obtain ⟨S,hS,e,k,hr,H⟩ := (ColorPlan.structural h hi).demand h.feasible ht hc
    obtain ⟨i,rfl⟩ := (X.mem _).mp hS
    have hu : i ∈ X.outsideSites :=
      mem_sdiff.mpr ⟨mem_univ _,fun hi' => hn ⟨i,hi'⟩ _ _ H⟩
    exact fun hd => X.ordinary_hit h hi K b c σ H hr hm
      (hd.mono_right (subset_biUnion_of_mem (fun i => (X.ordinary h hi i).buy G b c) hu))
  intro w π σ b c s _ U e f r W hn he hf _ hr
  obtain ⟨j,rfl⟩ := (X.mem _).mp W.second
  have hu : j ∈ X.outsideSites :=
    mem_sdiff.mpr ⟨mem_univ _,fun hj => hn ⟨j,hj⟩ rfl⟩
  obtain ⟨R,hs⟩ := (X.site s).exists_regular h hi
  have hw : ¬Disjoint ({e,f,r} : Edges V) (X.single s) :=
    not_disjoint_iff.mpr ⟨e,by simp,W.left⟩
  have hg := C.guard h hi hs W.second W.ne hw
  obtain ⟨k,hk⟩ := C.tag_of_red W.red
  have H : C.Incidence (X.entry j) {e,f,r} f k :=
    ⟨W.triad,W.contact h.feasible,W.right,C.single_edge_blue h.feasible W.second W.right,
      e,C.single_edge_blue h.feasible W.first W.left,r,W.red,hk,insert_comm _ _ _⟩
  have hm := active_not_paid h K W he hf hr
  exact fun hd => X.ordinary_hit h hi K b c σ H ⟨_,H,hg⟩ hm
    (hd.mono_right (subset_biUnion_of_mem (fun i => (X.ordinary h hi i).buy G b c) hu))

theorem outside_bound (P : X.Plans) :
    X.outside P (X.ordinaryExtra h hi) ≤ 116 * X.outsideSites.card := by
  unfold outside
  simp only [ordinaryExtra,Fintype.expect_const,← sum_mul,P.law_total,one_mul]
  exact X.ordinary_cost h hi X.outsideSites

end
end Tuza.ColorPlan.RegularIndex
