import Tuza.TicketJoint
import Tuza.FanTips

/-! # Naming exterior contacts by their third vertices

For each released book choose its base endpoints. The orientation of a
contact at this base is determined by which edge is on a single. This
lets one transfer a set of nominated contact triangles to a set of
vertices, preserving its cardinality and the labels of both edges.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {b x a : V} {D : Tickets.Tests V} {e d r : Sym2 V} {S : Finset (Sym2 V)}

theorem release_ends (C : ColorPlan G F) (h : IsFeasible (triangles G) F)
    (i : C.release) : ∃ b x, x ≠ b ∧ s(b,x) ∈ fixedEdges i.val := by
  obtain ⟨ho,hc⟩ := mem_filter.mp (C.ordinary i.property)
  have hi := (mem_sdiff.mp ho).1
  have hn := (h.valid _ hi).fixed_card (triangles_triple G)
  rw [ite_eq_left hc] at hn
  obtain ⟨f,hf⟩ := card_eq_one.mp (by omega : (fixedEdges i.val).card = 1)
  have hm : f ∈ fixedEdges i.val := by rw [hf]; simp
  clear hf
  induction f using Sym2.ind with | h b x =>
  exact ⟨b,x,(show G.Adj b x from h.support_edge hi (fixed_subset _ hm)).ne.symm,hm⟩

def names (C : ColorPlan G F) (b x : V) (hn : x ≠ b) (Y : V → V) (W : V → Bool) :
    Tickets.Tests V :=
  ⟨b,x,hn,fun a => decide (C.TicketUse x b a),Y,W⟩

theorem name_contact (hn : x ≠ b) (Y : V → V) (W : V → Bool)
    (ht : {e,s(b,x),r} ∈ triangles G)
    (hs : {S} ∈ F) (he : e ∈ S) (hb : C.Calls s(b,x) d) (hr : r ∉ extended G F) :
    ∃ a, C.UseOn (C.names b x hn Y W) a ∧ e = demandAt (C.names b x hn Y W) a ∧
      r = redAt (C.names b x hn Y W) a ∧ {e,s(b,x),r} = tri b x a := by
  obtain ⟨a,⟨hu,rfl,rfl⟩|⟨hu,rfl,rfl⟩⟩ := ticket_use_of_triangle ht hs he hb hr
  · refine ⟨a,?_,?_,?_,by rw [book_sides,insert_comm]⟩ <;>
      simp [names,UseOn,demandAt,redAt,hu.not_rev,hu]
  refine ⟨a,?_,?_,?_,by rw [book_sides,insert_comm,pair_comm]⟩ <;>
    simp [names,UseOn,demandAt,redAt,hu]

theorem name_contacts (C : ColorPlan G F) (h : IsFeasible (triangles G) F)
    (i : C.release) (Y : V → V) (W : V → Bool)
    (A : Finset (Finset (Sym2 V)))
    (H : ∀ T ∈ A, T ∈ triangles G ∧ ∃ S e f r, {S} ∈ F ∧ e ∈ S ∧
      f ∈ fixedEdges i.val ∧ r ∉ extended G F ∧ T = {e,f,r}) :
    ∃ D : Tickets.Tests V, s(D.b,D.x) ∈ fixedEdges i.val ∧ D.tip = Y ∧ D.want = W ∧
      ∃ idx : A ↪ V, (univ.image idx).card = A.card ∧
        ∀ T, C.UseOn D (idx T) ∧ T.val = tri D.b D.x (idx T) := by
  obtain ⟨b,x,hn,hf⟩ := C.release_ends h i
  obtain ⟨ho,hc⟩ := mem_filter.mp (C.ordinary i.property)
  have hs := (h.valid _ (mem_sdiff.mp ho).1).fixed_card (triangles_triple G)
  rw [ite_eq_left hc] at hs
  obtain ⟨d,hd,_⟩ := C.input _ i.property
  have hb : C.Calls s(b,x) d := ⟨_,i.property,hf,hd⟩
  have hu (T : A) : ∃ a, C.UseOn (C.names b x hn Y W) a ∧ T.val = tri b x a := by
    obtain ⟨ht,S,e,f,r,hS,he,hf',hr,hT⟩ := H _ T.property
    obtain rfl := card_le_one.mp (by omega : (fixedEdges i.val).card ≤ 1) _ hf' _ hf
    rw [hT] at ht ⊢
    obtain ⟨a,ha,_,_,hh⟩ := name_contact hn Y W ht hS he hb hr
    exact ⟨a,ha,hh⟩
  choose idx hi hj using hu
  have hinj : Function.Injective idx := by
    intro T U ht
    exact Subtype.ext ((hj T).trans (by rw [ht,← hj]))
  refine ⟨C.names b x hn Y W,hf,rfl,rfl,⟨idx,hinj⟩,?_,fun T => ⟨hi T,hj T⟩⟩
  change (univ.image idx).card = A.card
  rw [card_image_of_injective _ hinj,card_univ,Fintype.card_coe]

theorem UseOn.presentation (U : C.UseOn D a) (h : IsFeasible (triangles G) F) :
    tri D.b D.x a ∈ triangles G ∧
    tri D.b D.x a = {s(D.b,D.x),demandAt D a,redAt D a} ∧
    (∃ S, {S} ∈ F ∧ demandAt D a ∈ S) ∧ redAt D a ∉ extended G F := by
  unfold UseOn at U
  unfold demandAt redAt
  split_ifs at U ⊢
  · exact ⟨by rw [tri_swap]; exact U.triangle h,by rw [book_sides,pair_comm],U.single,U.red.out⟩
  exact ⟨U.triangle h,book_sides _ _ _,U.single,U.red.out⟩

namespace TicketPortfolio
variable (P : C.TicketPortfolio D)

def users := (P.L ∪ P.M ∪ P.B) ∪ (P.Z ∪ P.I)
def contacts := P.users.image (tri D.b D.x)

theorem user (hu : a ∈ P.users) : C.UseOn D a := by
  rcases mem_union.mp hu with hl | hi
  · rcases mem_union.mp hl with hm | hb
    · exact (P.group.probe _ hm).use
    exact (P.group.light _ hb).use
  exact (P.extra _ hi).use

theorem users_card : P.users.card = P.count := by
  rw [users,card_union_of_disjoint P.separate,card_union_of_disjoint P.group.separate,
    card_union_of_disjoint P.group.split,card_union_of_disjoint P.distinct,count]
  omega

theorem contacts_card (h : IsFeasible (triangles G) F) : P.contacts.card = P.count := by
  rw [contacts,card_image_of_injOn, P.users_card]
  exact fun _ ha _ _ he => tri_tip_inj ((P.user ha).presentation h).1 he

theorem light_hit {c : V → Bool} (ha : a ∈ P.B)
    (hc : Simultaneous c (demandAt D a) s(D.b,D.x)) : s(D.b,D.x) ∈ P.edges true c := by
  obtain ⟨hc,hu⟩ := (activation D a c).mpr hc
  exact P.mem_edges.mpr ((P.serves true c hc).light rfl a ha hu)

theorem collective_hit {c : V → Bool} {coin : Bool} (hp : ¬ P.pairedMode) (ha : a ∈ P.I)
    (hc : Simultaneous c (demandAt D a) s(D.b,D.x)) : s(D.b,D.x) ∈ P.edges coin c := by
  obtain ⟨hc,hu⟩ := (activation D a c).mpr hc
  exact P.mem_edges.mpr ((P.serves coin c hc).extra hp a ha hu)

end TicketPortfolio

namespace Register
variable (R : C.Register) (h : IsFeasible (triangles G) F)

def contacts := univ.biUnion fun i => (R.portfolio i).contacts

include h

theorem unique_book {i j : C.release} {T : Finset (Sym2 V)}
    (ht : T ∈ (R.portfolio i).contacts) (he : R.edge j ∈ T) : i = j := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
  obtain ⟨_,ht,⟨S,hs,hd⟩,hr⟩ := ((R.portfolio i).user ha).presentation h
  rw [ht,mem_insert,mem_insert,mem_singleton] at he
  obtain ⟨hj,hc⟩ := mem_filter.mp (C.ordinary j.property)
  have hsp : R.edge j ∈ support j.val := fixed_subset _ (R.base j)
  rcases he with he|he|he
  · exact R.distinct h he.symm
  · rw [he] at hsp
    have heq := h.owner (mem_sdiff.mp hj).1 hs hsp (by simpa using hd)
    rw [heq] at hc
    simp at hc
  rw [he] at hsp
  exact (hr (mem_union_left _ (support_subset_occupied (mem_sdiff.mp hj).1 hsp))).elim

theorem contacts_card : R.contacts.card = ∑ i, (R.portfolio i).count := by
  unfold contacts
  rw [card_biUnion]
  · exact sum_congr rfl fun i _ => (R.portfolio i).contacts_card h
  intro i _ j _ hij
  refine disjoint_left.mpr fun T ht hu => hij (R.unique_book h ht ?_)
  obtain ⟨a,_,rfl⟩ := mem_image.mp hu
  simp [edge,book_sides]

end Register
end
end Tuza.ColorPlan
