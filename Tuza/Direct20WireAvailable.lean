import Tuza.Direct20WireQuote
import Tuza.Direct22Description

/-! ## §22. Availability of the individual rows from Sections 17 and 21 -/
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


variable {t d k b' l' n s : Sym2 V}

theorem quote_cost (L : DraftRow K (X.entry i)) (μ : Moves V)
    (hm : ∀ T, (quotePort L T).legal (μ T)) :
    movesCost μ = ((∑ T ∈ L.requests, (μ T).fee : ℚ) : ℝ) := by
  unfold movesCost
  congr 1
  symm
  refine sum_subset (subset_univ _) ?_
  intro T _ ht
  simpa only [quotePort,dite_eq_right ht,Port.legal] using hm T

theorem quote_feasible (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (P : X.Plans) (L : DraftRow K (X.entry i)) (H : L.Funded) :
    Feasible h K P (simple (quotePort L)) := by
  intro W₀ E μ v₀ long _ he _ _ _ hm
  obtain ⟨q,Q,hp,hq,hf⟩ := quote_receipt.{v,v} L μ h hi P H hm
  refine ⟨_,q,Q,hp,?_,?_,?_,?_,?_,?_⟩
  · rw [quote_cost L μ hm]
    have hu : prepCost W₀ ((simple (quotePort L)).list W₀ μ) = 0 := by
      simp [prepCost,Description.list,simple]
    rwa [hu,add_zero]
  · rintro w s _ T ⟨rfl,ht,_⟩ _
    exact hf T ht
  · exact fun hE => (show False from he.mp hE).elim
  · exact fun _ _ _ _ _ hh => hh.1
  · exact fun _ _ _ _ _ hh _ _ => ⟨(quotePort_active L).mpr hh.2.1,hh.2.2⟩
  exact fun _ _ _ _ _ _ _ _ _ hh => (quotePort_active L).mpr hh.2.1

variable (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) (K : C.BlockKit) (P : X.Plans)
include h hi

theorem available_quoted (L : DraftRow K (X.entry i)) (H : L.Funded) :
    Available h K P i := ⟨_,quote_feasible h hi P L H⟩

theorem available_duo (hm : i ∈ Draft21.sites X) : Available h K P i := by
  obtain ⟨R,hr⟩ := duo_guarded X h hi K hm
  exact available_quoted h hi K P R hr.funded

theorem available_original (A : C.TripleOne (X.entry i) e f g r t)
    (hf : C.fullTriangles f = C.basicTriangles f)
    (hg : C.fullTriangles g = C.basicTriangles g)
    (hb : C.baseTriangles e = ∅) : Available h K P i := by
  obtain ⟨R,hr⟩ := original_guarded h K A hf hg hb
  exact available_quoted h hi K P R hr.funded

variable (A₁ : C.ThirdGrowth (X.entry i) e f g r)
    (H : C.SideBase (X.entry i) e g p d t)
    (ho : t ∉ extended G F) (hn : t ≠ r)
include A₁ H ho hn

theorem available_three (J : C.SideBase (X.entry i) e f b' l s) : Available h K P i := by
  obtain ⟨R,hr,_⟩ := different_short_funded h hi K A₁ H ho hn J
  exact available_quoted h hi K P R hr

theorem available_row (hx : ¬ExteriorThird22 C (X.entry i) e f g) :
    Available h K P i := by
  obtain ⟨R,hr⟩ := different_row_funded h hi K A₁ H ho hn hx
  exact available_quoted h hi K P R hr

theorem available_different :
    Available h K P i ∨ ∃ b l s, C.SideBase (X.entry i) g e b l s ∧ s ∉ extended G F ∧
      ({e,b,s} : Edges V) ∈ C.fullTriangles e \ C.basicTriangles e := by
  refine (different_funded h hi K A₁ H ho hn).imp_left ?_
  rintro ⟨R,hr⟩
  exact available_quoted h hi K P R hr

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
