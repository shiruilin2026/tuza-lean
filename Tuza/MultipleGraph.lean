import Tuza.MultipleRow

/-! # A basic edge links at most two distinct single sites (§16) -/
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


def HasBasic (i : Fin (singleCount F)) (T : Edges V) : Prop :=
  ∃ f ∈ X.entry i, T ∈ C.basicTriangles f

include h in
theorem basic_join {j : Fin (singleCount F)} (hij : i ≠ j)
    (hf : f ∈ X.entry i) (ht : T ∈ C.basicTriangles f) (hh : X.HasBasic j T) :
    ∃ g r, C.PriorityJoin (X.entry i) (X.entry j) f g r ∧ T = {f,g,r} := by
  obtain ⟨g,hg,hg'⟩ := hh
  obtain ⟨_,_,_,_,_,he⟩ := C.mem_basicTriangles.mp hg'
  have hT : g ∈ T := by rw [he]; simp
  obtain ⟨ht,p,hp,r,hr,rfl⟩ := C.mem_basicTriangles.mp ht
  rw [mem_insert,mem_insert,mem_singleton] at hT
  have heq : g = p := (hT.resolve_left fun hh => hij (X.away h hf (hh ▸ hg))).resolve_right
    (ne_of_mem_of_not_mem (mem_union_left _ (IsFeasible.single_sub (X.entry_single j) hg)) hr)
  exact ⟨p,r,⟨X.entry_single i,X.entry_single j,hf,heq ▸ hg,hr,ht⟩,rfl⟩

include h in
theorem basic_unique {j l : Fin (singleCount F)} (hij : i ≠ j) (hil : i ≠ l)
    (hi : X.HasBasic i T) (hj : X.HasBasic j T) (hl : X.HasBasic l T) : j = l := by
  obtain ⟨f,hf,ht⟩ := hi
  obtain ⟨g,r,J,rfl⟩ := X.basic_join h hij hf ht hj
  obtain ⟨g',r',J',hT⟩ := X.basic_join h hil hf ht hl
  have hg : g' ∈ ({f,g,r} : Edges V) := by rw [hT]; simp
  rw [mem_insert,mem_insert,mem_singleton] at hg
  have hn : g' ≠ f := fun hh => hil (X.away h hf (hh ▸ J'.second))
  have heq := (hg.resolve_left hn).resolve_right (ne_of_mem_of_not_mem
    (mem_union_left _ (IsFeasible.single_sub (X.entry_single l) J'.second)) J.outer)
  exact X.away h J.second (heq ▸ J'.second)

namespace MultipleRow
variable {X : C.RegularIndex} {j : Fin (singleCount F)}
    (A : X.MultipleRow i) (B : X.MultipleRow j)

theorem request_at (ht : T ∈ A.requests) : T ∈ A.localContacts := by
  rw [A.partition]
  exact mem_union_left _ (mem_union_left _ ht)

theorem demand_at (ht : T ∈ A.demands) : T ∈ A.localContacts := by
  rw [A.partition]
  exact mem_union_left _ (mem_union_right _ ht)

include h hinj
theorem pays_for (hne : i ≠ j) (ht : T ∈ A.demands) (hu : T ∈ B.localContacts) :
    C.TransferAt (X.entry j) T := by
  obtain ⟨f,hf,hT,H⟩ := A.demand_out h hinj ht
  obtain ⟨g,r,J,he⟩ := X.basic_join h hne hf hT (B.basic_at h hu)
  exact ⟨_,_,_,_,H,J,he⟩

theorem exclusive (hne : i ≠ j) : Disjoint A.demands B.demands := by
  refine disjoint_left.mpr fun T ht hu => ?_
  have H := A.pays_for h hinj B hne ht (B.demand_at hu)
  rw [B.atSite] at H
  unfold demands at hu
  split_ifs at hu with hH hL
  · exact B.sizes.sending_short h hinj (le_trans (by decide : 2 ≤ 3) hH) hu H
  · have hh := B.sizes.sending_zero h hinj H
    change 2 ≤ (C.exteriorBases s(B.b,B.d)).card at hL
    omega
  exact notMem_empty _ hu

end MultipleRow
end RegularIndex
end
end Tuza.ColorPlan
