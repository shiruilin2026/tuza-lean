import Tuza.Sub18Settlement
import Tuza.MergedPool

/-! # Recovering the retained E purchase from the light user’s own basic service -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut Tuza.Requests
namespace RestrictedPair
variable {N L : C.Nomination} {Z : C.Short19Request}
    (P : RestrictedPair N L Z) (Y : C.ScarceTable) (h : IsOptimal (triangles G) F)
    (hi : C.DistinctInputs) (hr : Y.rate Z.dest = .C4)
    (U : C.MarkBuy) {K : C.BlockKit} {σ : C.B → Fin 3}
    {T : Edges V} {e k : Sym2 V}

/-- The rest of the purchases serve basic triangles at the light
demand independently of this joint account. -/
def LightService (K : C.BlockKit) (U : C.MarkBuy) (L : C.Nomination) :=
  ∀ σ c T, T ∈ C.basicTriangles L.demand → ¬ K.secured true σ c T →
    ¬Disjoint T (U true σ c)

theorem unsecured {f p : Sym2 V} (ho : p ∉ extended G F) (ha : act e f c) :
    ¬K.secured true σ c {e,f,p} := by
  rintro ⟨q,hq,hb⟩
  have hh : Cut.same c q = true ∧ q ∈ extended G F := by
    rcases hb with ⟨hu,hc⟩|hb
    · exact ⟨hc,mem_union_left _ (in_old_support (mem_sdiff.mp hu).1)⟩
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hb
    rw [Block.buy,ite_eq_left (by simp [Block.allEdges]),K.edges] at hi
    obtain ⟨hd,hc⟩ := mem_filter.mp hi
    exact ⟨hc,C.zone_sub_extended (mem_filter.mp (C.sub i.property)).1 (Cut.mem_prune.mp hd).1⟩
  rw [mem_insert,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl
  · exact Bool.false_ne_true (ha.1.symm.trans hh.1)
  · exact Bool.false_ne_true (ha.2.symm.trans hh.1)
  exact ho hh.2

include h
theorem from_light (hs : LightService K U L) : P.Needs U := by
  intro he
  have hl := P.light
  rw [he] at hl
  have hx : C.TicketUse N.b N.x P.y ∨ C.TicketUse N.x N.b P.y := by
    unfold Light at hl
    split at hl
    · exact .inr hl
    exact .inl hl
  obtain ⟨_,_,_,hy,H⟩ := P.mixed.coincident h hx
  obtain ⟨T,ht,ht'⟩ := H.single
  have hd : s(N.x,P.y) = L.demand :=
    L.own_demand h.feasible ht ht' (by rw [P.triangle,he]; simp [tri])
  have hs' : C.BasicKey s(N.x,P.y) s(N.x,N.a) := (P.mixed.second_basic h hx).2.2.2.1
  have hT : {s(N.a,P.y),s(N.x,P.y),s(N.x,N.a)} ∈ triangles G := by
    rw [eq_swap (a := N.x) (b := P.y),← tri]
    exact triangle_mem G (hy.adj h.feasible) (H.single.adj h.feasible).symm N.use.red.adj
  obtain ⟨S,hS,hS'⟩ := hy
  have hb : {s(N.a,P.y),s(N.x,P.y),s(N.x,N.a)} ∈ C.basicTriangles L.demand := by
    rw [← hd]
    exact C.mem_basicTriangles.mpr ⟨hT,_,C.single_nonbase h.feasible hS hS',_,
      hs'.1,insert_comm _ _ _⟩
  intro σ c ha
  obtain ⟨q,hq,hq'⟩ := not_disjoint_iff.mp (hs σ c _ hb (unsecured hs'.1 ha))
  exact ⟨q,hq',hq⟩

end RestrictedPair

end
end Tuza.ColorPlan

