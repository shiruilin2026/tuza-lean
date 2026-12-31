import Tuza.Direct22Design
import Tuza.Direct15Registry
import Tuza.Direct20Registry

/-! ## §22. The resulting simultaneous payment -/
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
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {U : C.MarkBuy}


open Draft14 Draft14.Direct20 Draft19
namespace Groups
variable {L : Groups X}

open Credits.Priority (key)
open Tuza.Requests (Offer)
variable {o o' : Offer} {t d k u l' n : Sym2 V}
    {i' : Fin (singleCount F)} {w : JointDraw V} {s : Coin V}

namespace Registry

variable {h : IsOptimal (triangles G) F} {P : X.Plans} {R : Registry L}
    {O : L.other → Omission V} {q : L.other → ℝ} {M : L.other → X.Orders}
    {W₀ : Wire X} {μ : L.other → Moves V} {v₀ : JointDraw V → Supply F}
    {N : Edges V → Tuza.Requests.Neighbor} {Q : Edges V → X.Orders}
    {long : Fin (singleCount F) → Edges V → Prop}

namespace Designed

variable (H : R.Designed h P W₀ v₀ long μ N Q)
include H
theorem ready (hu : W₀.U = R.calls) : L.ready N W₀ h := by
  have hi (j : L.primes) : ∃ i, X.entry i = j.val := (X.mem _).mp (L.client j).single
  refine ⟨?_,fun T hc => ((H T).team hc).1,?_⟩
  · intro j hj hc
    have hs : L.Sends j.val (L.batch.request j) .prime := .prime j hj
    rw [hu]
    exact mem_filter.mpr ⟨mem_univ _,.inl ⟨⟨_,_,hs⟩,by rw [hs.how_eq h];decide⟩,hc⟩
  intro j hj hn
  obtain ⟨i,hi⟩ := hi j
  have hs : L.Sends (X.entry i) (L.batch.request j) .prime := by
    rw [hi];exact .prime j hj
  have hx := (H _).valid hn i hs
  rw [hi] at hx
  exact hx

omit H in
theorem sub_pre (hp : W₀.pre = R.pre W₀ μ) (a : L.other) :
    (R.row a).list W₀ (μ a) ⊆ W₀.pre := by
  rw [hp]
  exact subset_biUnion_of_mem (fun a => (R.row a).list W₀ (μ a)) (mem_univ a)

theorem local_rows (hp : W₀.pre = R.pre W₀ μ) (hw : R.works h K P)
    (he : L.ForEarly v₀) (hv : validLong X long) :
    ∃ (O : L.other → Omission V) (q : L.other → ℝ) (M : L.other → X.Orders), ∀ a, Local (R.row a) h K P W₀ R.paired (μ a) v₀ long (O a) (q a) (M a) := by
  have hl (a : L.other) : X.entry (L.siteNo a) ∈ L.other := by rw [L.siteEntry]; exact a.property
  choose O q M hc using fun a => hw a W₀ R.paired (μ a) v₀ long R.paired_late (R.sitePaired a)
    hv (he.2.1 _ (L.siteLate a) (hl a)) (sub_pre hp a) (fun T => (H T).legal a)
  exact ⟨O,q,M,hc⟩

theorem choices (hu : W₀.U = R.calls) (hp : W₀.pre = R.pre W₀ μ)
    (hc : ∀ a, Local (R.row a) h K P W₀ R.paired (μ a) v₀ long (O a) (q a) (M a))
    (he : L.ForEarly v₀) (hv : validLong X long) :
    L.ChoicesP R.paired W₀ h K P N O q long v₀ (fun _ _ => combine (L := L) X M Q) := by
  refine ⟨H.ready hu,?_,he.1,?_,?_,?_⟩
  · intro a
    simpa only [L.siteEntry] using (hc a).pay
  · intro a d p r e hr J hd w s ho
    rw [←L.siteEntry a] at J hd
    exact (H _).four a ((hc a).four d _ _ _ hr J hd w s ho) d p r e hr J rfl hd
  · simp only [Fintype.expect_const]
    exact budget h P R W₀ μ hu hp hc (N := N) (Q := Q) fun T => (H T).bound
  exact secure h P R W₀ μ hv hc (N := N) (Q := Q) (fun T => ⟨(H T).safe.both,(H T).safe.outside⟩)

end Designed

end Registry
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
