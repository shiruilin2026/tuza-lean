import Tuza.MultipleIndependentProvider
import Tuza.CountedBound

/-! # The first cover omits all dispensable heads at a long provider -/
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


theorem discount_shared (A : C.ThirdGrowth (X.entry i) f g m r)
    (H : C.SideBase (X.entry i) f m a d r) (J : C.SideBase (X.entry i) f g b l t)
    (M : Contract C) (hm : ∀ w s b c T, ¬M i w s b c T) :
    X.NetClaim K P D L M i (339/4) := by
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
  have ha : ∃ Z : C.MarkBuy, markBill (C := C) Z ≤ 18 ∧
      ∀ σ c T k, C.Incidence (X.entry i) T f k → ¬C.Dispensable (X.entry i) T →
        ¬K.secured true σ c T → ¬Disjoint T (Z true σ c) := by
    by_cases hm : t ∈ extended G F
    · obtain ⟨q,hq⟩ := C.tag_of_red J.red
      have hq' : q ∈ extended G F := by
        by_contra hq'
        exact hq' ((C.exterior_tag hq hq') ▸ hm)
      refine ⟨fun _ _ _ => ∅,by norm_num [markBill],?_⟩
      intro σ c T k I hn hs _
      obtain rfl := A.retained_match h hinj H J I hn hq
      exact hs (history h I hq')
    by_cases hn : ∃ T k, C.Incidence (X.entry i) T f k ∧ ¬C.Dispensable (X.entry i) T
    · obtain ⟨T,k,I,hn⟩ := hn
      obtain ⟨p,hp,ht,rfl⟩ := A.retained_exterior h hinj H J hm I hn
      obtain ⟨Z,hz,_,hw⟩ := heads (K := K) ht h1 hp
      refine ⟨Z,hz,?_⟩
      intro σ c T k I hn hs hu
      obtain ⟨q,_,hT,rfl⟩ := A.retained_exterior h hinj H J hm I hn
      exact hw true σ c _ hs hu ⟨rfl,contact_of_same_red hT ht rfl rfl⟩
    exact ⟨fun _ _ _ => ∅,by norm_num [markBill],fun _ _ _ _ I hh => False.elim (hn ⟨_,_,I,hh⟩)⟩
  obtain ⟨Z,hZ,hz⟩ := ha

  have R₂ := common (K := K) B.triangle H.triangle hne h2 B.trial.blue h3 (H.call.blue h.feasible) false
  obtain ⟨_,R₃⟩ := A.reserved_split h hinj H J B K
  obtain ⟨Y,hY,_,hy⟩ := R₂.pair R₃
  let V' : C.MarkBuy := fun b σ c => Z b σ c ∪ Y b σ c
  obtain ⟨R,hc,hR,hfee,hDue⟩ := TicketSite.light_receipt h.feasible A.single
    (U := {{m,a,r}}) (fun _ ht => (mem_singleton.mp ht).symm ▸ A.third_light H A.basic.1)
  have hf := R.light_net hR hc (by simpa using hfee)
  refine ⟨R,fun _ => X.noRequests,fun _ _ => V',?_,?_,hR.safe⟩
  · have hp := (Rat.cast_le (K := ℝ)).mpr ((MarkBuy.union_bound (C := C) Z Y).trans (add_le_add hZ hY))
    simp only [ClaimCost, Fintype.expect_const,hf,X.no_orders,zero_add]
    norm_num at hp ⊢
    linarith only [hp]
  intro w
  constructor
  · exact fun b _ c s T h => False.elim (hm w s b c T h)
  intro coin σ c s T n k I hn hs ha
  have hw := hy coin σ c T hs (ha.mono_right subset_union_right)
  have ht := I.full
  rcases A.location h I.2.2.1 with rfl|rfl|rfl
  · exfalso
    cases coin
    · exact hw (.inr (.inl ⟨rfl,_,I,hn⟩))
    exact hz _ _ _ _ I hn hs (ha.mono_right subset_union_left)
  · exfalso
    by_cases hh : T ∈ C.basicTriangles n
    · obtain rfl := A.short_basic B hh
      cases coin
      · exact hw (.inl ⟨.inl rfl,.inl rfl⟩)
      exact hw (.inr (.inr (.inl ⟨rfl,rfl⟩)))
    have ht' := mem_sdiff.mpr ⟨ht,hh⟩
    rw [A.one_short h hinj H A.basic.1 J,mem_singleton] at ht'
    exact hw (.inr (.inr (.inr ht')))
  rw [A.singleton h H,mem_singleton] at ht
  cases coin
  · exact False.elim (hw (.inl ⟨.inl rfl,.inr ht⟩))
  exact .inr (.inr (.inl (hDue K σ c T (mem_singleton.mpr ht) hs)))


end RegularIndex
end
end Tuza.ColorPlan

