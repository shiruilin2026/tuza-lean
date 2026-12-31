import Tuza.MultipleReserveHeadSplit

/-! # Covering all heads promises at a double giver for a total cost of 102 and a half -/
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

theorem reserved_double (hu : i ∈ X.doubleGivers) (M : Contract C)
    (hm : ∀ w s b c T, M i w s b c T → b = true ∧ X.Gives i T) :
    X.NetClaim K P D L M i (205/2) := by
  have hd := (mem_filter.mp hu).2
  obtain ⟨f,g,m,r,A⟩ := ManyDisp.growth h hinj (X.entry_single i) hd
    (mem_filter.mp (X.double_sub hu)).2.1
  obtain ⟨⟨a,d,H⟩,⟨b,l,t,J⟩,he⟩ := X.supply_shared h hinj A hd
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

end RegularIndex
end
end Tuza.ColorPlan
