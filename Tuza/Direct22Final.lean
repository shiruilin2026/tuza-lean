import Tuza.Direct22Joint
import Tuza.Direct17Shared
import Tuza.Direct15Groups

/-! ## §§14–22. Construction of the common policy on every normalized family -/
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


theorem make (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans) (hr : ∀ i ∈ late X, LateRow X i) :
    ∃ (L : Groups X) (R : Registry L), R.works h K P := by
  obtain ⟨L,ha⟩ := group_rows h hi K P hr
    (fun _ _ _ _ _ _ _ _ _ _ _ A H J => SharedRow.available_shared h hi K P A H J)
  choose A hw using fun a : L.other => ha (L.siteNo a) (by rw [L.siteEntry];exact a.property)
  exact ⟨L,⟨A⟩,hw⟩

theorem realize [Nonempty V] (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans) (hr : ∀ i ∈ late X, LateRow X i) :
    realizedP h X K P := by
  obtain ⟨L,R,hw⟩ := make h hi K P hr
  obtain ⟨v₀,hs⟩ := early_exists h L
  refine ⟨R.paired,R.paired_late,?_⟩
  intro long hv
  obtain ⟨W₀,μ,N,Q,hu,hp,H⟩ := design h hi R P hs hv
  obtain ⟨O,q,M,hc⟩ := H.local_rows hp hw hs hv
  exact ⟨L,W₀,N,O,q,v₀,_,H.choices hu hp hc hs hv⟩

theorem build (G : SimpleGraph V) (hn : 0 < packingNumber G) : Draft23Build G 21 24 := by
  have hv : Nonempty V := by
    have ht : (triangles G).Nonempty := by
      by_contra hh
      have hem : IsCover (triangles G) ∅ := fun T h => False.elim (hh ⟨T,h⟩)
      have hc : coveringNumber G ≤ 0 := hem.tau_le
      exact hn.not_ge ((elementary_bounds G).1.trans hc)
    obtain ⟨t,ht⟩ := ht
    obtain ⟨v,_⟩ := (mem_triangles G).mp ht
    exact ⟨v⟩
  intro O B N C _ _ _ hi K X P
  exact paymentP hi (realize N.optimal hi K P (fun _ hL => remaining20 X N.optimal hi hL))

end Registry
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
