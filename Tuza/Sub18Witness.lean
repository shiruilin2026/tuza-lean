import Tuza.Sub18Receiver
import Tuza.Sub18Geometry
import Tuza.Unified18Exception

/-! # Identifying the single light user and its orientation on the exceptional base -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut Tuza.Requests
structure RestrictedPair (N L : C.Nomination) (Z : C.Short19Request) where
  y : V
  side : Bool
  mixed : C.ShortMixed N.b N.x N.a y Z.demand Z.other Z.red
  light : Light C N.b N.x L.a side
  diff : L.a ≠ N.a
  triangle : L.contact = tri N.b N.x L.a
  activated : ∀ c, L.active c → lightOn N.b N.x L.a side c

namespace TicketSheet
variable (A : C.TicketSheet J) (h : IsOptimal (triangles G) F)

include h
omit [Fintype J] in
theorem twin {Z : C.Short19Request} (i k : J) (hn : i ≠ k)
    (he : (A.row k).book = (A.row i).book)
    (hm : ∃ y, C.ShortMixed (A.row i).b (A.row i).x (A.row i).a y Z.demand Z.other Z.red) :
    Nonempty (RestrictedPair (A.row i) (A.row k) Z) := by
  have hd : (A.row k).a ≠ (A.row i).a :=
    fun ha => hn (A.at_pair k h.feasible he ha).symm
  have hb : (A.row k).base = (A.row i).base := by rw [A.label _ h.feasible,he,A.label _ h.feasible]
  have hx := (A.row k).use
  obtain ⟨y,hy⟩ := hm
  rcases Sym2.eq_iff.mp hb with ⟨hb,hx'⟩|⟨hb,hx'⟩
  · rw [hb,hx'] at hx
    refine ⟨y,false,hy,hx,hd,by rw [Nomination.contact,hb,hx'],?_⟩
    intro c ha
    rw [Nomination.active,Nomination.demand,Nomination.base,hb,hx'] at ha
    exact ha
  rw [hb,hx'] at hx
  refine ⟨y,true,hy,hx,hd,by rw [Nomination.contact,hb,hx',tri_swap],?_⟩
  intro c ha
  rw [Nomination.active,Nomination.demand,Nomination.base,hb,hx'] at ha
  exact ha

theorem sole_light (i : J) (hp : (A.row i).role = .prime)
    (hl : (A.rangeAt (A.row i).book .light).card = 1) :
    ∃ k : J, i ≠ k ∧ (A.row k).role = .light ∧ (A.row k).book = (A.row i).book ∧
      ∀ l, (A.row l).role = .light → (A.row l).book = (A.row i).book → l = k := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (A.rangeAt (A.row i).book .light).card by omega)
  obtain ⟨k,hk,hr,rfl⟩ := (A.belongs _).mp hz
  refine ⟨k,?_,hr,hk,?_⟩
  · rintro rfl
    rw [hp] at hr
    contradiction
  intro l hp' hh
  exact A.at_pair l h.feasible (hh.trans hk.symm)
    (card_le_one.mp hl.le _ ((A.belongs _).mpr ⟨l,hh,hp',rfl⟩) _ hz)

end TicketSheet

end
end Tuza.ColorPlan

