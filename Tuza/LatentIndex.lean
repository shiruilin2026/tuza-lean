import Tuza.DirectBudget
import Tuza.LatentMixed
import Tuza.LatentNeighbor

/-! # One free latent edge for each eligible fan with unique paired red -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f g r k : Sym2 V} {a x y u : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {K : C.BlockKit} {b : Bool} {c : V → Bool} {σ : C.B → Fin 3}


def SafeLatent (C : ColorPlan G F) (e : Sym2 V) : Prop :=
  (∃ k, C.LatentChoice e k) ∧ C.PaysChoices {e} ∅

theorem FanChoice.safe (A : C.FanChoice a x y u)
    (hn : ∀ p i j, ¬C.OrdinaryChoice a x p i j) : C.SafeLatent s(a,x) := by
  refine ⟨⟨_,a,x,y,u,rfl,rfl,A⟩,⟨?_,?_⟩⟩
  · intro e he I hI hc
    obtain rfl := mem_singleton.mp he
    exact False.elim (A.openEdge ⟨I,hI,hc⟩)
  intro v w p he i j U
  rw [mem_singleton,Sym2.eq_iff] at he
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact False.elim (hn _ _ _ U)
  exact False.elim (hn _ _ _ U.swap)

theorem FanLengths.reverse (A : C.FanLengths a x y u) : C.FanLengths a y x u :=
  ⟨A.second,A.first,by rw [Sym2.eq_swap]; exact A.long⟩

include h
theorem FanChoice.mixed (A : C.FanChoice a y x u) (hb : C.OrdinarySpoke s(x,u)) :
    C.SafeLatent s(a,y) :=
  A.safe fun _ _ _ => A.lengths.reverse.mixed_guard h
    (by rw [tri_swap_last]; exact A.single) hb A.partner

theorem FanChoice.by_neighbor {d w : V} {I J : PageGroup (Sym2 V)}
    (A : C.FanChoice a y x u) (ho : ¬∃ L ∈ books (F \ C.B), s(a,x) ∈ closings G L)
    (B : C.SpokeFan w x u d I J) (hij : I ≠ J) : C.SafeLatent s(a,y) := by
  have hs : {tri a x y} ∈ F := by rw [tri_swap_last]; exact A.single
  have hs' : {tri x a y} ∈ F := by rw [tri_swap]; exact hs
  have ht : {tri x u w} ∈ F := by rw [← tri_rotate]; exact B.single
  obtain ⟨hout,hw,_⟩ := A.lengths.reverse.exterior h hs
  have hne : tri x a y ≠ tri x u w := by
    intro heq
    have ht' := (h.feasible.valid _ hs').subset (mem_singleton_self _)
    have hau := triangle_ends ht' (show s(x,a) ∈ _ by simp [tri])
      (show s(x,u) ∈ _ by rw [heq]; simp [tri]) (by simp) (by simp) (tri_distinct hw).2.2.symm
    exact hout (mem_union_left _ (IsFeasible.single_sub hs' hau))
  obtain ⟨Q,hQ,hyu⟩ := A.partner
  have M : C.FanGate x a y u w := ⟨hs',ht,hne,A.lengths.reverse,hout,
    by rw [← book_sides,tri_swap]; exact hw,
    mem_biUnion.mpr ⟨_,C.single_ordinary hQ,by simpa using hyu⟩⟩
  exact A.safe fun _ _ _ R => M.distinct_books h R B hij ho

include hi in
theorem FanChoice.by_guard {w : V} (A : C.FanChoice a y x u) (hw : {tri x u w} ∈ F)
    (hd : C.Dispensable (tri x u w) (tri a x u)) : C.SafeLatent s(a,y) :=
  A.safe fun _ _ _ => C.fan_guard h hi (by rw [tri_swap_last]; exact A.single)
    A.lengths.reverse hw A.partner hd

theorem LatentChoice.fan (A : C.LatentChoice e r) (hs : {S} ∈ F) (he : e ∈ S) :
    ∃ f, C.FanWitness S f r := by
  obtain ⟨v,w,l,t,rfl,rfl,B⟩ := A
  have heq := singleton_injective (h.feasible.owner hs B.single
    (by simpa using he : s(v,w) ∈ support {S}) (by simp [tri]))
  exact ⟨_,hs,v,w,l,t,heq,rfl,rfl,B.lengths⟩

end
end Tuza.ColorPlan
