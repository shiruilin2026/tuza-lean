import Tuza.Joint18Cancel

/-! # Identifying both possible demands and the shared red for a paired D′ request -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}

namespace Nomination
variable (N : C.Nomination)

/-- The basic pair has request ruw and singles ruv and rwz.
The base use on the first side is a left or right addition on ru,
or the shared-red addition uvw. Coordinates are still local. -/
structure PairedAt (N : C.Nomination) (r u w v : V) : Prop where
  prime : N.role = .prime
  paired : N.paired = true
  coordinates :
    (N.b = r ∧ N.a = u ∧ N.y = w ∧ N.flag = true) ∨
    (N.b = u ∧ N.a = r ∧ N.y = w ∧ N.flag = false) ∨
    (N.b = v ∧ N.x = w ∧ N.a = u ∧ N.y = r ∧ N.flag = false)

namespace PairedAt
variable {N} (H : N.PairedAt r u w v)
include H

theorem side : ∃ y t, C.PairSide r u w v y t N.demand N.base := by
  have h := N.use
  unfold demand base
  rcases H.coordinates with ⟨hb,ha,_⟩|⟨hb,ha,_⟩|⟨hb,hx,ha,_⟩
  · rw [hb,ha] at h ⊢
    exact ⟨_,_,.left _ h⟩
  · rw [hb,ha] at h ⊢
    rw [eq_swap (a := u) (b := r)]
    exact ⟨_,_,.right _ h⟩
  rw [hb,hx,ha] at h ⊢
  exact ⟨_,_,.shared h⟩

theorem common : ∃ q ∈ tri r u w, q ∈ N.contact := by
  rcases H.coordinates with ⟨hb,ha,_⟩|⟨hb,ha,_⟩|⟨hb,hx,ha,_⟩
  · exact ⟨s(r,u),by simp [tri],by rw [contact,hb,ha]; exact tip_edge _ _ _⟩
  · exact ⟨s(r,u),by simp [tri],by rw [contact,hb,ha,eq_swap]; exact tip_edge _ _ _⟩
  exact ⟨s(u,w),by simp [tri],by rw [contact,hb,hx,ha,eq_swap]; simp [tri]⟩

theorem inactive (ha : N.active c) (hw : spin N.b N.y N.flag c) : ¬ joint r u w c := by
  obtain ⟨hn,he⟩ := N.bits ha
  rw [joint_spin]
  unfold spin at hw ⊢
  rcases H.coordinates with ⟨hb,hu,hy,hf⟩|⟨hb,hu,hy,hf⟩|⟨hb,hx,hu,hy,hf⟩
  · rw [hb,hy,hf] at hw
    simp [hw]
  · rw [hb,hy,hf] at hw
    cases hr : c r <;> cases hw' : c w <;> cases hu' : c u <;> simp [hr,hw',hu'] at hw ⊢
  rw [hb,hy,hf] at hw
  rw [hb,hx] at hn
  rw [hx,hu] at he
  cases hr : c r <;> cases hw' : c w <;> cases hv' : c v <;> simp [he,hr,hw',hv'] at hw hn ⊢

end PairedAt
end Nomination

namespace TicketSheet
variable (A : C.TicketSheet J) (hv : IsFeasible (triangles G) F) (U : A.Reserve) (j : J)

include hv

theorem waive_pair (H : (A.row j).PairedAt r u w v)
    (ha : A.alone hv U j) (hc : A.waive hv U j b c) :
    (A.row j).active c ∧ ¬ joint r u w c ∧
      (A.row j).base ∈ (A.register hv U).edges b c := by
  obtain ⟨hx,hs,he⟩ := A.waived hv U j ha hc
  exact ⟨hx,H.inactive hx hs,he⟩

theorem after_cancel (ha : A.alone hv U j) (b : Bool) :
    mass (A.retainedUse hv U j b) + mass (A.waive hv U j b) = mass (A.row j).active := by
  have ht := partition (A.row j).active (A.waive hv U j b)
  have he : (fun c => (A.row j).active c ∧ A.waive hv U j b c) = A.waive hv U j b := by
    ext c
    exact ⟨And.right,fun hc => ⟨(A.waived hv U j ha hc).1,hc⟩⟩
  rw [he] at ht
  unfold retainedUse
  linarith only [ht]

end TicketSheet

end
end Tuza.ColorPlan

