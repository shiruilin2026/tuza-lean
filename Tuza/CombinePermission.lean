import Tuza.ShortAssignedBase
import Tuza.LatentBudget

/-! # From the local permission rules to the joint coverage condition (§17.2)

Requests, permissions and individual designations are fixed before
the vertex colors. The opposite endpoint of a designation must
protect it even when this incidence could otherwise be discarded.
For regular sites this is enforced by an order. -/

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
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (Q : X.Orders) (Y : X.Extra)

abbrev Grants := (X.sites → Bool) → Equiv.Perm (Sym2 V) → (C.B → Fin 3) →
    Bool → Finset (Sym2 V) → Finset (Sym2 V) → Prop

def externalSite (S : Finset (Sym2 V)) := ∀ z, S ≠ X.single z

/-- Local coverage can fail only for a granted basic designation.
The fields require one direction of permission per contact, and
translate permission against a regular demand into a protection order. -/
structure Coordinated (P : X.Grants) : Prop where
  localHit : ∀ w π σ b c, ∀ S, {S} ∈ F → X.externalSite S →
    ∀ T e k, C.Incidence S T e k → (C.retained S e k ∨ ∃ U, P w π σ b U T) →
    ¬K.secured b σ c T → Disjoint T (Y w π σ b c) →
      P w π σ b S T ∧ ∃ U f r, C.PriorityJoin S U e f r ∧ T = {e,f,r}
  exclusive : ∀ w π σ b S U e f r, C.PriorityJoin S U e f r →
    P w π σ b S {e,f,r} → ¬P w π σ b U {e,f,r}
  ordered : ∀ w π σ b z, w z = true → ∀ U e f r, C.CommonContact (X.single z) U e f r →
    P w π σ b U {e,f,r} → f ∈ (Q w z e).active b

include h hinj in
theorem Coordinated.remainder {P : X.Grants} (H : X.Coordinated K Q Y P) :
    X.Remainder K Q Y := by
  constructor
  · intro w π σ b c T ht hc hu hn hd
    obtain ⟨S,hS,e,k,hr,hi⟩ := (ColorPlan.structural h hinj).demand h.feasible ht hc
    have he : X.externalSite S := fun z hs => hn z e k (hs ▸ hi)
    obtain ⟨hg,U,f,r,J,rfl⟩ := H.localHit w π σ b c S hS he _ _ _ hi (.inl hr) hu hd
    have W := J.common h.feasible
    have hU : C.Incidence U {e,f,r} f r :=
      ⟨J.contact,hc,J.second,C.single_edge_blue h.feasible J.right J.second,e,
        C.single_edge_blue h.feasible J.left J.first,r,.inl J.outer,.inl ⟨J.outer,rfl⟩,
        insert_comm _ _ _⟩
    have hU' : X.externalSite U := fun z hs => hn z f r (hs ▸ hU)
    exact H.exclusive w π σ b S U e f r J hg (H.localHit w π σ b c U J.right hU' _ _ _ hU
      (.inr ⟨S,hg⟩) hu hd).1
  intro w π σ b c z hw U e f r W hU he hf hn hr hd
  obtain ⟨R,L⟩ := (X.site z).exists_regular h hinj
  have hg := C.guard h hinj L W.second W.ne
    (show ¬Disjoint ({e,f,r} : Finset _) (X.single z) from not_disjoint_iff.mpr ⟨e,by simp,W.left⟩)
  obtain ⟨k,hk⟩ := C.tag_of_red W.red
  have hi : C.Incidence U {e,f,r} f k := ⟨W.triad,W.contact h.feasible,W.right,
    C.single_edge_blue h.feasible W.second W.right,e,C.single_edge_blue h.feasible W.first W.left,
    r,W.red,hk,insert_comm _ _ _⟩
  exact hn (H.ordered w π σ b z hw U e f r W (H.localHit w π σ b c U W.second hU _ _ _ hi
    (.inl ⟨_,hi,hg⟩) (active_not_paid h K W he hf hr) hd).1)

end RegularIndex
end
end Tuza.ColorPlan
