import Tuza.Direct17Costs

/-! ## §17. Net charge and omitted incidences on the shared row -/
namespace Tuza.ColorPlan.RegularIndex.Direct22
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 (Coin)
open MultipleRow (Head16 chance16 trigger16 billed16 heads16 total16 price16 triggered16)
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T R W : Edges V}
    {f g m a p e l r : Sym2 V} {X : C.RegularIndex}
    {i : Fin (singleCount F)} {K : C.BlockKit}
    {J : Type j} [Fintype J] {A : C.TicketSheet J} {D : A.Reserve}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {U : C.MarkBuy}


open Draft14 Draft14.Direct20 Draft19
namespace Groups
variable {h : IsOptimal (triangles G) F} {hi : C.DistinctInputs}
    {P : X.Plans} {D₀ : Direct20.Policy X} {L : Groups X} {R₀ : Direct20.Book D₀ h K P}
    {O : L.other → Omission V} {q : L.other → ℝ}

open Credits.Priority (key)
open Tuza.Requests (Offer)
variable {o o' : Offer} {t d k u l' n : Sym2 V}
    {i' : Fin (singleCount F)} {w : JointDraw V} {s : Coin V}
    {E : Finset (Fin (singleCount F))} {N : Edges V → Tuza.Requests.Neighbor}
    {W₀ : Wire X} {long : Fin (singleCount F) → Edges V → Prop}
    {v₀ : JointDraw V → Supply F}

open Direct17 (special unserved limit works)
namespace SharedRow
variable {q₀ : ℚ} {D₁ : Finset (Edges V)} {μ : Moves V}


def omitRow (C : ColorPlan G F) (f t : Sym2 V) (D₁ : Finset (Edges V)) (μ : Moves V) :
    Omission V :=
  fun w s b T => unserved C f t (inbox C f t μ) (gates μ) w s b T ∨
    opening D₁ (gates μ) w s b T

variable (B : List X i f t q₀ D₁) (hm : B.ok μ)
include B hm

theorem omitted (ha : omitRow C f t D₁ μ w s b T) :
    b = true ∧ (B.row T).active ∧ ¬(μ T).gate w s := by
  rcases ha with ⟨rfl,ht,hn,hg⟩|⟨rfl,ht,hg⟩
  · refine ⟨rfl,active B (.inl ht),?_⟩
    by_cases hs : T ∈ special C f t
    · exact hg hs
    have hh : ¬(μ T).fee < 0 :=
      fun hx => hn (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht,hs⟩,hx⟩)
    exact ((accepts B hm ht hs).resolve_left (by linarith)).2 w s
  exact ⟨rfl,active B (.inr ht),hg⟩

theorem bill {Q : X.Orders}
    (hp : X.totalOrders P Q ≤ ((∑ T ∈ both C f t D₁, fee X i D₁ q₀ T : ℚ) : ℝ)) :
    charge X i f t D₁ q₀ μ + X.totalOrders P Q + movesCost μ ≤ 86 := by
  have hd := B.separate.mono_left (show special C f t ⊆ C.basicTriangles f from filter_subset _ _)
  have he := received_bound B hm
  rw [both,sum_union hd,Rat.cast_add] at hp he
  simp only [charge,limit,net,sum_add_distrib,Rat.cast_add]
  linarith only [hp,he]

theorem feasible (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans)
    (hp : Nonempty (Pay.{v,v} K (X.entry i) (omitRow C f t D₁ μ) (charge X i f t D₁ q₀ μ)))
    (he : i ∈ E ↔ (simple B.row).paired) :
    ∃ O q Q, Local (simple B.row) h K P W₀ E μ v₀ long O q Q := by
  obtain ⟨Q,hq,hQ⟩ := orders B h hi P
  refine ⟨_,_,Q,hp,?_,?_,fun ha => False.elim (he.mp ha),
    fun _ _ _ _ _ ha => (omitted B hm ha).1,
    fun _ _ _ _ _ ha _ _ => (omitted B hm ha).2,
    fun _ _ _ _ _ _ _ _ _ ha => (omitted B hm ha).2.1⟩
  · simpa [prepCost,Description.list,simple] using bill B hm hq
  intro w s b T ha hr
  obtain rfl := (omitted B hm ha).1
  apply hQ
  rcases ha with ⟨_,ht,_⟩|⟨_,ht,_⟩
  · exact mem_union_left _ (by_contra fun hh => regular_guard h hi hr (B.others _ ht hh))
  exact mem_union_right _ ht

end SharedRow
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
