import Tuza.Direct22Ends
import Tuza.Direct16Pair
import Tuza.MultipleBoundary

/-! ## §22. Every outstanding request has two actual single ends -/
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

theorem joined (h : IsOptimal (triangles G) F) (hb : X.HasBasic i T)
    (hp : SinglePartner F (X.entry i) T) : ∃ z : Ends X T, z.i = i := by
  obtain ⟨j,hj,H⟩ := X.basic_other h hb hp
  obtain ⟨f,hf,ht⟩ := hb
  obtain ⟨g,r,J,he⟩ := X.basic_join h hj.symm hf ht H
  exact ⟨⟨_,_,_,_,_,J,he⟩,rfl⟩

theorem Port.ends (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) {B : Port X i T}
    (ha : B.active) : ∃ z : Ends X T, z.i = i := by
  cases B with
  | closed => exact False.elim ha
  | quote o H hd =>
    obtain ⟨e,he,ht,_⟩ := H.duty.basic
    exact joined h ⟨e,he,ht⟩ H.duty.partner
  | ask A he ht =>
    exact joined h (A.basic_at h (A.ask_local16 ht)) (A.ask_single16 h ht)
  | intake A he ht =>
    exact joined h (A.basic_at h (A.receive_local16 ht)) (A.receive_single16 h hi he ht)
  | special f t q A ht =>
    obtain ⟨_,_,_,_,_,_,_,H,U,_,_,_⟩ := A.exists_data
    obtain ⟨W,g,r,D,ho,he⟩ := H.common_long h U (mem_filter.mp ht).1
    obtain ⟨j,rfl⟩ := (X.mem W).mp D.second
    exact ⟨⟨_,_,_,_,_,⟨D.first,D.second,D.left,D.right,ho,D.triad⟩,he⟩,rfl⟩
  | spare hd hb => exact joined h hb hd.1
  | giant _ _ ht | double _ ht _ =>
    obtain ⟨j,_,g,r,J,he⟩ := ht
    exact ⟨⟨_,_,_,_,_,J,he⟩,rfl⟩

theorem Sends.ends (h : IsOptimal (triangles G) F) {m : Mode} (H : L.Sends (X.entry i) T m) :
    ∃ z : Ends X T, z.i = i := by
  obtain ⟨Z,he,ht⟩ := H.link h
  obtain ⟨j,hj⟩ := (X.mem _).mp Z.joined.right
  exact ⟨⟨i,j,Z.demand,Z.other,Z.red,by rw [←he,hj]; exact Z.joined,ht.symm⟩,rfl⟩

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
