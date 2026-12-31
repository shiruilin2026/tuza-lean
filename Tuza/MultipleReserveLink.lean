import Tuza.MultipleReserveKeys

/-! # Witnesses for a unique reserve at a two-option priority site -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T W R : Finset (Sym2 V)}
    {e f g k m n a b d l p q r s t r' a' d' b' l' s' : Sym2 V}
    {u v w x y z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

def ReserveLink (C : ColorPlan G F) (S : Edges V) (k r p : Sym2 V) :=
  ∃ e ∈ S, ∃ a d b l, C.Calls a d ∧ C.Calls b l ∧ {k,b,p} ∈ triangles G ∧
    {e,a,r} ∈ triangles G ∧ C.Clashes l d ∧ ∃ z ∈ a, z ∈ r ∧ z ∉ k ∧ ∃ x ∈ k, x ∈ r

def ReserveMate (C : ColorPlan G F) (S T : Edges V) :=
  T ∈ C.scarceSites ∧ ¬C.CrossedPair T ∧ ∃ k ∈ T, ∃ r p,
    C.BaseKey k r ∧ C.BaseKey k p ∧ r ≠ p ∧ (∀ q, C.BaseKey k q → q = r ∨ q = p) ∧
    C.ReserveLink S k r p ∧ C.ReserveLink S k p r

include h hinj in
theorem ReserveLink.unique (hs : {S} ∈ F) (hw : {W} ∈ F)
    (H : C.ReserveLink S k r p) (J : C.ReserveLink W k r p) : S = W := by
  obtain ⟨e,he,a,d,b,l,ha,hb,ht,hu,hc,z,hz,hzr,hzk,x,hx,hx'⟩ := H
  obtain ⟨e',he',a',d',b',l',ha',hb',ht',hu',hc',y,hy,hyr,hyk,_⟩ := J
  obtain rfl := partner_of_same_red ht ht'
  obtain rfl := hb.same_base hb' h.feasible
  have hz' : z = y := by
    induction r using Sym2.ind with
    | h u v =>
      rw [Sym2.mem_iff] at hzr hyr hx'
      grind only
  subst y
  obtain rfl := ha.same_if_clash h hinj ha' (C.calls_free h.feasible hb) hc hc' hz hy
  rw [insert_comm] at hu hu'
  obtain rfl := partner_of_same_red hu hu'
  exact singleton_injective (h.feasible.owner hs hw (by simpa using he) (by simpa using he'))

include h hinj in
theorem ReserveMate.unique (hs : {S} ∈ F) (hw : {W} ∈ F)
    (H : C.ReserveMate S T) (J : C.ReserveMate W T) : S = W := by
  obtain ⟨_,hh,k,hk,r,p,hr,hp,hne,hall,H,_⟩ := H
  obtain ⟨_,_,m,hm,s,t,hs',ht',hn,_,J,J'⟩ := J
  have hkm : k = m := by
    by_contra hk'
    by_cases h' : r = s
    · exact hh ⟨k,hk,m,hm,hk',_,_,hp,hs',h' ▸ hne.symm⟩
    exact hh ⟨k,hk,m,hm,hk',_,_,hr,hs',h'⟩
  subst m
  rcases hall _ hs' with rfl|rfl <;> rcases hall _ ht' with rfl|rfl
  · contradiction
  · exact H.unique h hinj hs hw J
  · exact H.unique h hinj hs hw J'
  contradiction

end Tuza.ColorPlan
