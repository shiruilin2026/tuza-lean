import Tuza.Short19Team
import Tuza.ZGeometry

/-! # The ordinary two-request case of Z with scarce recipients (§19)

For each fan we construct both requests and pay only for the long edge
locally. The two short contacts use the common table, including when
other fans also issue requests at one or both destinations.
-/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T U W : Edges V} {e f r k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Tuza.Requests (crossing)

structure Z19Site (C : ColorPlan G F) (S : Edges V) where
  o : V
  x : V
  y : V
  u : V
  shape : S = tri o x y
  fan : C.ClassZ o x y u
  first : C.scarceSites
  left : s(x,u) ∈ first.val
  second : C.scarceSites
  right : s(y,u) ∈ second.val

namespace Z19Site
variable (A : C.Z19Site S)

def long : C.MarkBuy := fun _ _ => longCross s(A.x,A.y)

def requests (h : IsOptimal (triangles G) F) : Bool → C.Short19Request
  | false => ⟨S,A.first,s(A.o,A.x),s(A.x,A.u),s(A.o,A.u),by
      refine Eq.mpr (congrArg (fun T => C.PriorityJoin T A.first.val s(A.o,A.x) s(A.x,A.u) s(A.o,A.u)) A.shape) ?_
      exact A.fan.request h (mem_filter.mp A.first.property).2.1.1 A.left⟩
  | true => ⟨S,A.second,s(A.o,A.y),s(A.y,A.u),s(A.o,A.u),by
      refine Eq.mpr (congrArg (fun T => C.PriorityJoin T A.second.val s(A.o,A.y) s(A.y,A.u) s(A.o,A.u)) A.shape) ?_
      rw [tri_swap_last]
      exact A.fan.flip.request h (mem_filter.mp A.second.property).2.1.1 A.right⟩

theorem local_long : C.MarkBound A.long (fun b σ c => (A.long b σ c).card) 19 1 := by
  refine (MarkBound.exact_size (d := 2) ?_).relax (by decide) le_rfl
  intro σ
  exact (Cut.Reads.same s(A.x,A.y)).by_one _ fun c t hh => by simp [long,longCross,crossing,hh]

include h

theorem long_price :
    C.tallyWeight (fun b σ c => (A.long b σ c).card) = 58 := by
  have he := triangle_subset_edges G ((h.feasible.valid _ A.fan.single).subset
    (mem_singleton_self _)) (show s(A.x,A.y) ∈ tri A.o A.x A.y by simp [tri])
  rw [C.tally_exact]
  exact_mod_cast longCross_bill C he

include hi in
theorem different :
    (A.requests h false).dest ≠ (A.requests h true).dest := by
  intro hd
  have he := (A.requests h false).same_contact h.feasible (Classical.choice
    (C.scarceTable h hi)) (A.requests h true) hd rfl
  exact A.fan.distinct h he.1

theorem short_only {K : C.BlockKit} {b σ c}
    (I : C.Incidence S T e k) (hn : ¬K.secured b σ c T)
    (hd : Disjoint T (A.long b σ c)) :
    ∃ j, (A.requests h j).contact = T := by
  have I' := I
  rw [A.shape] at I'
  rcases A.fan.lengths.contact_cases h A.fan.single I' with ⟨_,ht⟩|he|⟨_,ht⟩
  · exact ⟨false,ht.symm⟩
  · have hc : crossing e c := (I.unpaid hn).1
    have hm : e ∈ T := by obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := I; simp
    subst e
    exact False.elim (disjoint_left.mp hd hm (by simp [long,longCross,hc]))
  exact ⟨true,ht.symm⟩

end Z19Site

namespace RegularIndex

variable (X : C.RegularIndex) (P : X.Plans) (K : C.BlockKit)
    {Z : Finset (Edges V)} (A : ∀ i : Z, C.Z19Site i.val)

include h hi A in
theorem settle_Z19 [Nonempty V] (L : C.KLabels X.shortMembers) :
    X.LocalPageTeam P K (X.mainGroup ∪ Z) (X.selectedRule L)
      (169/2 * X.fanMembers.card +
        (86 * C.scarceSites.card + 14 * C.release.card + 86 * X.shortMembers.card) +
        82 * Z.card)
      19 (X.fanMembers.card + (packingNumber G + 2 * X.shortMembers.card) + Z.card) := by
  let R (j : Z × Bool) := (A j.1).requests h j.2
  let u (i : Z) : C.MarkTally := fun b σ c => ((A i).long b σ c).card
  have hu : C.MarkBound (MarkBuy.pack (fun i => (A i).long)) (fun b σ c => ∑ i, u i b σ c)
      19 Z.card := by
    simpa [u] using MarkBound.pack (fun i => (A i).local_long)
  have hb : C.tallyWeight (fun b σ c => ∑ i, u i b σ c) ≤ 58 * Z.card := by
    rw [C.tally_sum u]
    simp [u,fun i => (A i).long_price h,mul_comm]
  have he : 82 * (Z.card : ℝ) = 58 * Z.card + 12 * Fintype.card (Z × Bool) := by
    simp; ring
  rw [he]
  refine X.settle19 h hi P K R L hu hb ?_
  intro b σ c S hs T e k I _ hn hd
  let i : Z := ⟨S,hs⟩
  have hm : (A i).long b σ c ⊆ MarkBuy.pack (fun i => (A i).long) b σ c :=
    subset_biUnion_of_mem (fun i => (A i).long b σ c) (mem_univ i)
  obtain ⟨j,hj⟩ := (A i).short_only h I hn (hd.mono_right hm)
  exact ⟨(i,j),hj⟩

end RegularIndex

end
end Tuza.ColorPlan

