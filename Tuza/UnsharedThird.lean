import Tuza.UnsharedHome

/-! # A spoke sharing its red with the third contact gives the same two prices -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R U W Z : Edges V} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets

namespace ThirdGrowth
variable (A : C.ThirdGrowth S f g m r) (J : C.SideBase S f m b d r)
include A h J

theorem third_giant (B : C.Primary g a r) (H : C.OrdinarySpoke a) :
    ∃ i, C.Giant S f g m a r i := by
  have hs : S = {f,g,m} := by
    exact Subset.antisymm (fun _ hu => by
      rw [mem_insert,mem_insert,mem_singleton]
      exact A.location h hu) (insert_subset A.first (insert_subset A.second
        (singleton_subset_iff.mpr A.last)))
  obtain ⟨i,hb,ha,hoff⟩ := H
  have H' := (J.exterior B.outer).2
  exact ⟨i,A.single,hs,hb,ha,hoff,B.outer,B.triangle,A.unique,A.empty,
    .inr H',fun _ hk => A.same_key h (.inr hk) (.inr H')⟩

theorem third_short_home (K : C.BlockKit) (B : C.Primary g a r)
    (hg : C.fullTriangles g ⊆ C.basicTriangles g) : K.HomeCost S (77/2) := by
  have hf := C.single_edge_blue h.feasible A.single A.first
  have hF := h.feasible.occupied_edges (IsFeasible.single_sub A.single A.first)
  have hgb := C.single_edge_blue h.feasible A.single A.second
  have hmb := C.single_edge_blue h.feasible A.single A.last
  have ha := C.nonbase_blue B.partner
  have hb := J.call.blue h.feasible
  have hne : ({g,a,r} : Edges V) ≠ {m,b,r} := by
    intro heq
    have hm : g ∈ ({m,b,r} : Edges V) := by rw [← heq]; simp
    rw [mem_insert, mem_insert, mem_singleton] at hm
    rcases hm.resolve_left A.gm with rfl|rfl
    · exact C.tagged_partner_out h.feasible A.single A.last J.triangle B.tag A.second
    exact B.outer (mem_union_left _ (IsFeasible.single_sub A.single A.second))
  have hw := BlockKit.OfferedPart.common (K := K) B.triangle J.triangle hne hgb ha hmb hb false
  obtain ⟨Z,hZ,_,hU⟩ := hw.pair (BlockKit.OfferedPart.blue_tail hf hF)
  refine ⟨fun c σ => Z false σ c,?_,?_⟩
  · intro c σ T p k I _ hn hd
    apply hU _ _ _ _ hn hd
    rcases A.location h I.2.2.1 with rfl|rfl|rfl
    · exact .inr ⟨rfl,I.demand_mem⟩
    · exact .inl ⟨.inl rfl,.inl (A.short_basic B (hg I.full))⟩
    exact .inl ⟨.inl rfl,.inr (mem_singleton.mp ((A.singleton h J) ▸ I.full))⟩
  unfold markBill at hZ
  have hn : 0 ≤ 𝔼 c, 𝔼 σ, ((Z true σ c).card : ℚ) :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => Nat.cast_nonneg _
  simp only [Bool.false_eq_true,↓reduceIte] at hZ
  linarith only [hZ,hn]

theorem third_no_base (D : C.Giant S f g m a r i) : C.exteriorBases f = ∅ := by
  rw [←card_eq_zero,←card_exteriorOptions A.single A.first,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro k hk
  have H := mem_exteriorOptions.mp hk
  have hm := A.missed h (.inr (J.exterior A.basic.1).2)
  obtain rfl := D.long_class h H
  exact hm (.inr H.2)

end ThirdGrowth

namespace Giant
variable (A : C.Giant S f g m a r i) (J : C.SideBase S f m b d r)
include A h J

theorem third_site (K : C.BlockKit) :
    ∃ P : C.TicketSite S, P.DuoRoles ∧ P.fee = 5 ∧
      ∀ σ c, ¬K.secured true σ c {m,b,r} → ¬act g a c → P.Due {m,b,r} true c := by
  have hs : ∀ T, C.BasicSpoke g T → T = {g,a,r} := by
    rintro T ⟨hT,p,s,hp,hs,rfl⟩
    obtain rfl := A.unique s ⟨hs,p,hp.nonbase,hT⟩
    exact contact_of_same_red hT A.triangle rfl rfl
  have hf : ¬ C.HasBasicSpoke m := by
    rintro ⟨T,hT,p,s,hp,hs,rfl⟩
    exact A.empty s ⟨hs,p,hp.nonbase,hT⟩
  have H := A.named_short.conditional h.feasible A.single A.second A.last (J.exterior A.outer)
    J.triangle (.inr rfl) hs (fun _ => hf)
  have hv : ∀ T ∈ ({{m,b,r}} : Finset (Edges V)), C.ConditionalUser S T g a :=
    fun T hT => (mem_singleton.mp hT).symm ▸ H
  obtain ⟨P,hr,hq,hd⟩ := conditional_site h.feasible A.single hv
  exact ⟨P,hr,by simpa using hq,fun σ c => hd K σ c _ (mem_singleton_self _)⟩

end Giant
end
end Tuza.ColorPlan
