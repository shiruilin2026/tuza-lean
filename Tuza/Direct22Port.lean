import Tuza.Direct19Credit
import Tuza.Direct15Target
import Tuza.Direct16Wire
import Tuza.Direct20WireDuty
import Tuza.Direct20WireGuard
import Tuza.ThirdGrant

/-! ## §§15–22. Choices on one side of one contact

The fee is positive for an outgoing transfer and negative for a
receipt. Regular orders and K prepayments are accounted for on the
individual row, so neither enters this number. -/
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

structure Move (V : Type v) where
  fee : ℚ
  gate : JointDraw V → Coin V → Prop

def blank : Move V := ⟨0,fun _ _ => False⟩
def paid (q : ℚ) : Move V := ⟨q,fun _ _ => False⟩
def received (q : ℚ) : Move V := ⟨-q,fun _ _ => True⟩
def wins (f g : Sym2 V) : Move V := ⟨0,fun w _ => key w.1 g < key w.1 f⟩
def belowAt (T : Edges V) (n : ℕ) : Move V := ⟨0,fun _ s => (s T).val < n⟩
def aboveAt (T : Edges V) (n : ℕ) : Move V := ⟨0,fun _ s => n ≤ (s T).val⟩

def Guard (C : ColorPlan G F) (S T : Edges V) (o : Offer) :=
  o = .standard → ∀ R e f r, C.PriorityJoin S R e f r → T = {e,f,r} → ¬C.Dispensable R T

def contactLate (X : C.RegularIndex) (i : Fin (singleCount F)) (f : Sym2 V) (T : Edges V) :=
  ∃ j ∈ late X, ∃ g r, C.PriorityJoin (X.entry i) (X.entry j) f g r ∧ T = {f,g,r}

structure Exceptional (C : ColorPlan G F) (S : Edges V) (f t : Sym2 V) (q : ℚ) : Prop where
  exists_data : ∃ g m r a d b l, C.ThirdGrowth S f g m r ∧ C.SideBase S f m a d r ∧
    C.SideBase S f g b l t ∧ t ∉ extended G F ∧ q = ThirdGrowth.cap C g r

inductive Port (X : C.RegularIndex) (i : Fin (singleCount F)) (T : Edges V)
  | closed
  | quote (o : Offer) (H : C.DraftDuty (X.entry i) T o) (hd : Guard C (X.entry i) T o)
  | ask (A : X.MultipleRow i) (he : A.eligible16) (ht : T ∈ A.ask16)
  | intake (A : X.MultipleRow i) (he : A.eligible16) (ht : T ∈ A.receive16)
  | special (f t : Sym2 V) (q : ℚ) (A : Exceptional C (X.entry i) f t q)
      (ht : T ∈ Direct17.special C f t)
  | spare (hd : C.Dispensable (X.entry i) T) (hb : ∃ e ∈ X.entry i, T ∈ C.basicTriangles e)
  | giant (f : Sym2 V) (H : X.GiantLong i f) (ht : contactLate X i f T)
  | double (f : Sym2 V) (ht : contactLate X i f T)
      (H : ∀ j g t, C.PriorityJoin (X.entry i) (X.entry j) f g t → T = {f,g,t} →
        X.AddedReceiver i f t ∧ ¬ C.Dispensable (X.entry j) T)

def Port.active (B : Port X i T) : Prop :=
  match B with
  | .closed => False
  | _ => True

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
