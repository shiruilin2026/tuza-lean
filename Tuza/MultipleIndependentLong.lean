import Tuza.MultipleIndependentDifferent

/-! # Paying the heads obligations of all long providers -/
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
namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i j : Fin (singleCount F)}
include h hinj


theorem independent_extra (hu : i ∈ X.givers) (hn : i ∉ X.doubleGivers)
    (M : Contract C) (hm : ∀ w s b c T, M i w s b c T → b = true ∧ X.Gives i T)
    (H : X.MarkClaim K P D L i (339/4)) :
    X.NetClaim K P D L M i (411/4) := by
  obtain ⟨Z,hz,hZ⟩ := X.single_head_offer h hinj K hu hn
  obtain ⟨R,Q,A,hq,hA,hR⟩ := H
  let B (w : JointDraw V) (s : Draw (ContactIndex V)) : C.MarkBuy :=
    fun b σ c => A w s b σ c ∪ Z b σ c
  refine ⟨R,Q,B,?_,?_,hR⟩
  · have hs (w) : X.ClaimCost P Q B w ≤ X.ClaimCost P Q A w + 18 := by
      have hx := expect_le_expect (s := univ) fun s _ =>
        MarkBuy.union_bound (C := C) (A w s) Z
      rw [expect_add_distrib,Fintype.expect_const] at hx
      have hv := (Rat.cast_le (K := ℝ)).mpr (hx.trans (add_le_add le_rfl hz))
      push_cast at hv
      unfold ClaimCost B
      linarith only [hv]
    have ht := expect_le_expect (s := univ) fun w _ => hs w
    conv_rhs at ht => rw [expect_add_distrib,Fintype.expect_const]
    change (𝔼 w, X.ClaimCost P Q A w) + R.fee ≤ 339/4 at hq
    linarith only [ht,hq,(Rat.cast_le (K := ℝ)).mpr R.net_le]
  intro w
  constructor
  · intro b σ c s T hp hs ha
    obtain ⟨rfl,hg⟩ := hm w s b c T hp
    exact hZ σ c T hg hs (ha.mono_right subset_union_right)
  intro b σ c s T e k I hd hs ha
  exact .inr (hA w b σ c s T e k I hd hs (ha.mono_right subset_union_left))

theorem independent_shared (A : C.ThirdGrowth (X.entry i) f g m r)
    (H : C.SideBase (X.entry i) f m a d r) (J : C.SideBase (X.entry i) f g b l t)
    (he : ∀ U n k, C.Incidence (X.entry i) U n k → C.Dispensable (X.entry i) U → n = f)
    (M : Contract C) (hm : ∀ w s b c T, M i w s b c T → b = true ∧ X.Gives i T) :
    X.NetClaim K P D L M i (411/4) := by
  obtain ⟨p,B⟩ := A.basic.primary
  have h1 := C.single_edge_blue h.feasible A.single A.first
  have h2 := C.single_edge_blue h.feasible A.single A.second
  have h3 := C.single_edge_blue h.feasible A.single A.last
  have hne : ({g,p,r} : Edges V) ≠ {m,a,r} := by
    intro he
    have hm : g ∈ ({m,a,r} : Finset _) := by rw [← he]; simp
    rw [mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with hh|rfl|rfl
    · exact A.gm hh
    · exact H.contact.miss h.feasible A.single A.second rfl
    exact A.basic.1 (mem_union_left _ (IsFeasible.single_sub A.single A.second))
  have R₁ := long_heads (K := K) h1 (h.feasible.occupied_edges (IsFeasible.single_sub A.single A.first))
  have R₂ := common (K := K) B.triangle H.triangle hne h2 B.trial.blue h3 (H.call.blue h.feasible) false
  obtain ⟨_,R₃⟩ := A.reserved_split h hinj H J B K
  obtain ⟨Y,hY,_,hy⟩ := (R₁.pair R₂).pair R₃
  obtain ⟨R,hc,hR,hfee,hDue⟩ := TicketSite.light_receipt h.feasible A.single
    (U := {{m,a,r}}) (fun _ ht => (mem_singleton.mp ht).symm ▸ A.third_light H A.basic.1)
  have hf := R.light_net hR hc (by simpa using hfee)
  refine ⟨R,fun _ => X.noRequests,fun _ _ => Y,?_,?_,hR.safe⟩
  · have hp := (Rat.cast_le (K := ℝ)).mpr hY
    simp only [ClaimCost, Fintype.expect_const,hf,X.no_orders,zero_add]
    norm_num at hp ⊢
    linarith only [hp]
  intro w
  constructor
  · intro coin σ c s T hM hs ha
    obtain ⟨rfl,n,k,I,_,hd⟩ := hm w s coin c T hM
    obtain rfl := he _ _ _ I hd
    exact hy true σ c T hs ha (.inl (.inl ⟨rfl,I.demand_mem⟩))
  intro coin σ c s T n k I hn hs ha
  have hw := hy coin σ c T hs ha
  have ht := I.full
  rcases A.location h I.2.2.1 with rfl|rfl|rfl
  · exfalso
    cases coin
    · exact hw (.inr (.inl ⟨rfl,_,I,hn⟩))
    exact hw (.inl (.inl ⟨rfl,I.demand_mem⟩))
  · exfalso
    by_cases hh : T ∈ C.basicTriangles n
    · obtain rfl := A.short_basic B hh
      cases coin
      · exact hw (.inl (.inr ⟨.inl rfl,.inl rfl⟩))
      exact hw (.inr (.inr (.inl ⟨rfl,rfl⟩)))
    have ht' := mem_sdiff.mpr ⟨ht,hh⟩
    rw [A.one_short h hinj H A.basic.1 J,mem_singleton] at ht'
    exact hw (.inr (.inr (.inr ht')))
  rw [A.singleton h H,mem_singleton] at ht
  cases coin
  · exact False.elim (hw (.inl (.inr ⟨.inl rfl,.inr ht⟩)))
  exact .inr (.inr (.inl (hDue K σ c T (mem_singleton.mpr ht) hs)))


theorem independent_long (hu : i ∈ X.givers) (hn' : i ∉ X.doubleGivers)
    (M : Contract C) (hm : ∀ w s b c T, M i w s b c T → b = true ∧ X.Gives i T)
    (hl : ∃ e ∈ X.entry i, 2 ≤ (C.basicTriangles e).card) :
    X.NetClaim K P D L M i (411/4) := by
  obtain ⟨_,hn,T,n,k,I,hk,hd⟩ := mem_filter.mp hu
  obtain ⟨e,f,g,r,A⟩ := provider_shape h hinj (X.giver_weak h hinj hu) hn hd hl
  have hh : n ≠ g := by rintro rfl; exact A.empty _ hk
  obtain ⟨κ,hκ,hb⟩ := dispense_bases h hinj A.single I hd
  have B := hb ⟨g,A.last⟩ hh.symm
  obtain ⟨a,d,t,H,tag⟩ := B.as_side A.last A.fm.symm
  have ho := A.outside h (k := κ ⟨g,A.last⟩) (.inr B)
  have ht : t ∉ extended G F := by rwa [C.exterior_tag tag ho]
  by_cases hne : t ≠ r
  · apply X.independent_extra h hinj K P D L hu hn' M hm
    exact X.duo_finish_at K P D L (A.provider_different h hinj H ht hne K)
      (X.empty_bill K P D L i) (by norm_num)
  obtain rfl := not_not.mp hne
  have hf : n ≠ f := by
    rintro rfl
    obtain ⟨p,P⟩ := A.basic.primary
    rw [A.short_basic P (I.basic hk)] at hd
    obtain ⟨l,M,hne⟩ := ManyDisp.off_basic h hinj A.single A.second A.last A.gm
      P.triangle P.outer hd
    exact hne (A.same_key h (.inr (H.exterior ht).2) (.inr M))
  have he := ((A.location h I.2.2.1).resolve_right (not_or.mpr ⟨hf,hh⟩))
  obtain ⟨b,l,u,J,_⟩ := (hb ⟨f,A.second⟩ hf.symm).as_side A.second A.fg.symm
  exact X.independent_shared h hinj K P D L A H J
    (fun U m j I' hd' => (dispense_unique h hinj A.single I hd I' hd').trans he) M hm

end RegularIndex
end
end Tuza.ColorPlan
