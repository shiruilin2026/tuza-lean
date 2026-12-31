import Tuza.MultiplePrepaid
import Tuza.DuoForcedShared

/-! # The second short exterior red blocks at most one long contact (§16) -/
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
  {U : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}


namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}


open MultipleLengths

include h hinj in
theorem forced_long (hf : f ∈ X.entry i) (hg : g ∈ X.entry i) (hne : g ≠ f)
    (hc : 2 ≤ (C.baseTriangles g).card) (hk : C.ExteriorOption g k)
    (hl : C.ExteriorOption f k) (hm : C.ExteriorOption g m) (hkm : k ≠ m)
    (ht : T ∈ C.basicTriangles f) (hb : X.DuoBlocks i T) :
    ∃ p, T = {f,p,m} ∧ {f,p,m} ∈ triangles G := by
  obtain ⟨S,_,p,q,r,J,rfl,hb⟩ := hb
  obtain ⟨_,a,_,b,_,ht⟩ := C.mem_basicTriangles.mp ht
  have hy : q = f := (X.join_right h J hf (by rw [ht]; simp)).symm
  subst q
  rcases hb with hy|⟨hs,hp⟩
  · have hh := ((hy.restrictions h hinj J).2.2.1 g hg hne).1
    omega
  obtain ⟨_,_,_,_,B⟩ := linked_of_exterior hg hf hne hk hl
  obtain ⟨_,_,U⟩ := hm.side hg hne
  obtain rfl := B.priority_forces h hinj J.flip U hm.1 hkm hs hp
  exact ⟨_,insert_comm ..,J.flip.contact⟩

include h hinj in
theorem one_long_open (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hx : 1 ≤ (C.exteriorBases s(v,x)).card) (hy : 2 ≤ (C.exteriorBases s(u,x)).card)
    (ht : T ∈ C.basicTriangles s(v,x)) (hr : R ∈ C.basicTriangles s(v,x)) (hn : T ≠ R) :
    ¬ X.DuoBlocks i T ∨ ¬ X.DuoBlocks i R := by
  obtain ⟨hf,hg,hd⟩ := A.arms h
  rw [←card_exteriorOptions A.single hf] at hx
  rw [←card_exteriorOptions A.single hg] at hy
  obtain ⟨k,hk⟩ := card_pos.mp hx
  obtain ⟨m,hm,hne⟩ := (option_two hy).avoid k
  have HH := fun {T} (ht : T ∈ C.basicTriangles s(v,x)) => X.forced_long h hinj
    (he.symm ▸ hf : s(v,x) ∈ X.entry i) (he.symm ▸ hg : s(u,x) ∈ X.entry i)
    hd A.bases (mem_exteriorOptions.mp (A.shared_options h hinj hk)) (mem_exteriorOptions.mp hk)
    hm hne.symm ht
  by_contra! hb
  obtain ⟨p,rfl,hp⟩ := HH ht hb.1
  obtain ⟨q,rfl,hq⟩ := HH hr hb.2
  exact hn ((partner_of_same_red hp hq) ▸ rfl)

end RegularIndex
end
end Tuza.ColorPlan
