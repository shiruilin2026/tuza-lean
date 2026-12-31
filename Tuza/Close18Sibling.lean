import Tuza.Close18Reduced

/-! # The second contact is a priority join with the light user's single -/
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
    (P : RestrictedPair N L Z) (h : IsOptimal (triangles G) F)

/-- A duty only at a second, unlisted, contact of this recipient. -/
def SecondDuty (K : C.BlockKit) (U : C.MarkBuy) (L : C.Nomination) (Z : C.Short19Request) :=
  ∀ T, {T} ∈ F → L.demand ∈ T → ∀ r,
    C.PriorityJoin Z.dest.val T Z.other L.demand r → r ≠ Z.red →
    ∀ σ c, ¬K.secured true σ c {Z.other,L.demand,r} →
      ¬Disjoint {Z.other,L.demand,r} (U true σ c)

include h
theorem via_second {K : C.BlockKit} {U : C.MarkBuy} (hs : SecondDuty K U L Z) :
    P.Needs U := by
  intro he
  have hl := P.light
  rw [he] at hl
  have hx : C.TicketUse N.b N.x P.y ∨ C.TicketUse N.x N.b P.y := by
    unfold Light at hl
    split at hl
    · exact .inr hl
    exact .inl hl
  obtain ⟨_,hf,hr,hy,H⟩ := P.mixed.coincident h hx
  obtain ⟨T,ht,ht'⟩ := H.single
  have hd : s(N.x,P.y) = L.demand :=
    L.own_demand h.feasible ht ht' (by rw [P.triangle,he]; simp [tri])
  have ho : s(N.x,N.a) ∉ extended G F := N.use.red.out
  have hT : {s(N.a,P.y),s(N.x,P.y),s(N.x,N.a)} ∈ triangles G := by
    rw [eq_swap (a := N.x) (b := P.y),← tri]
    exact triangle_mem G (hy.adj h.feasible) (H.single.adj h.feasible).symm N.use.red.adj
  have hn : s(N.x,N.a) ≠ Z.red := by
    rw [hr]
    intro hu
    rcases eq_iff.mp hu with ⟨_,he'⟩|⟨he',_⟩
    · exact P.diff (he.trans he'.symm)
    exact (H.single.adj h.feasible).ne he'
  have hh : C.PriorityJoin Z.dest.val T Z.other L.demand s(N.x,N.a) :=
    ⟨Z.joined.right,ht,Z.joined.second,hd ▸ ht',ho,by rw [hf,← hd];exact hT⟩
  have ha := hs T ht (hd ▸ ht') _ hh hn
  rw [hf,← hd] at ha
  intro σ c hu
  obtain ⟨q,hq,hq'⟩ := not_disjoint_iff.mp (ha σ c (unsecured ho hu))
  exact ⟨q,hq',hq⟩

theorem not_light {e p k : Sym2 V} {S T : Edges V}
    (J : C.PriorityJoin S T e p k) (N : C.Nomination) :
    N.contact ≠ {e,p,k} := by
  intro he
  have hh : N.base ∈ ({e,p,k} : Edges V) := he ▸ N.mem_base
  have hn (T : Edges V) (hT : {T} ∈ F) (ha : N.base ∈ T) : False := by
    obtain ⟨ho,hc⟩ := mem_filter.mp (C.ordinary N.book.property)
    have hu := h.feasible.owner (mem_sdiff.mp ho).1 hT (fixed_subset _ N.fixed)
      (show N.base ∈ support {T} by simpa using ha)
    rw [hu] at hc
    simp at hc
  rw [mem_insert,mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl|rfl
  · exact hn _ J.left J.first
  · exact hn _ J.right J.second
  exact J.outer (mem_union_left _ (in_old_support (mem_sdiff.mp (N.use.base.blue h.feasible)).1))

end RestrictedPair

end
end Tuza.ColorPlan

