import Tuza.SharedTicketsUse

/-! # Naming graph nominations in the two orientations of a base -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {S T : Finset (Sym2 V)}
    {a b x y z w : V} {t : Bool} {c : V → Bool}
    (h : IsOptimal (triangles G) F)

structure TicketSheet (C : ColorPlan G F) (J : Type*) where
  row : J → C.Nomination
  distinct : Function.Injective (fun j => (row j).contact)
  b : C.release → V
  x : C.release → V
  ne : ∀ i, x i ≠ b i
  base : ∀ i, s(b i,x i) ∈ fixedEdges i.val

namespace TicketSheet
variable (A : C.TicketSheet J) (j : J) (i : C.release)

omit [Fintype J] in
theorem make (hv : IsFeasible (triangles G) F) (N : J → C.Nomination)
    (hn : Function.Injective (fun j => (N j).contact)) :
    ∃ X : C.TicketSheet J, X.row = N := by
  choose b x he hf using C.release_ends hv
  exact ⟨⟨N,hn,b,x,he,hf⟩,rfl⟩

def slot (j : J) := ((A.row j).book,(A.row j).a)

def rangeAt (i : C.release) (r : TicketRole) :=
  (univ.filter fun j => (A.row j).book = i ∧ (A.row j).role = r).image (fun j => (A.row j).a)

def pairedAt (i : C.release) :=
  (univ.filter fun j => (A.row j).book = i ∧ (A.row j).paired = true).image (fun j => (A.row j).a)

def read {α : Type*} (f : J → α) (default : C.release × V → α) (i : C.release) (v : V) :=
  Function.extend A.slot f default (i,v)

def side (j : J) : Bool := decide ((A.row j).b ≠ A.b (A.row j).book)
def sign (j : J) := if A.side j then !(A.row j).flag else (A.row j).flag

def data (i : C.release) : Tickets.Tests V where
  b := A.b i
  x := A.x i
  diff := A.ne i
  side := A.read A.side (fun _ => false) i
  tip := A.read (fun j => (A.row j).y) Prod.snd i
  want := A.read A.sign (fun _ => false) i

theorem belongs {r} :
    a ∈ A.rangeAt i r ↔ ∃ j, (A.row j).book = i ∧ (A.row j).role = r ∧ (A.row j).a = a := by
  simp [rangeAt,and_assoc]

theorem member : (A.row j).a ∈ A.rangeAt (A.row j).book (A.row j).role :=
  (A.belongs _).mpr ⟨j,rfl,rfl,rfl⟩

theorem paired : a ∈ A.pairedAt i ↔
    ∃ j, (A.row j).book = i ∧ (A.row j).paired = true ∧ (A.row j).a = a := by
  simp [pairedAt,and_assoc]

variable (hv : IsFeasible (triangles G) F)
omit [Fintype J]
include hv

theorem label :
    (A.row j).base = s(A.b (A.row j).book,A.x (A.row j).book) := by
  let i := (A.row j).book
  obtain ⟨ho,hc⟩ := mem_filter.mp (C.ordinary i.property)
  have hm := (hv.valid _ (mem_sdiff.mp ho).1).fixed_card (triangles_triple G)
  rw [ite_eq_left hc] at hm
  exact card_le_one.mp (by omega : (fixedEdges i.val).card ≤ 1) _ (A.row j).fixed _ (A.base i)

theorem orientation :
    (A.side j = false ∧ (A.row j).b = A.b (A.row j).book ∧ (A.row j).x = A.x (A.row j).book) ∨
    (A.side j = true ∧ (A.row j).b = A.x (A.row j).book ∧ (A.row j).x = A.b (A.row j).book) := by
  rcases Sym2.eq_iff.mp (A.label j hv) with h|h
  · exact .inl ⟨by simp [side,h.1],h⟩
  exact .inr ⟨by simp [side,h.1,A.ne],h⟩

theorem contact :
    (A.row j).contact = tri (A.b (A.row j).book) (A.x (A.row j).book) (A.row j).a := by
  unfold Nomination.contact
  rcases A.orientation j hv with ⟨_,hb,hx⟩|⟨_,hb,hx⟩
  · rw [hb,hx]
  rw [hb,hx,tri_swap]

theorem injective : Function.Injective A.slot := by
  intro u v he
  obtain ⟨hi,ha⟩ := Prod.mk.inj he
  apply A.distinct
  dsimp only
  rw [A.contact u hv,A.contact v hv,hi,ha]

theorem at_row {α : Type*} (f : J → α) (default : C.release × V → α) :
    A.read f default (A.row j).book (A.row j).a = f j :=
  (A.injective hv).extend_apply f default j

theorem seen :
    (A.data (A.row j).book).side (A.row j).a = A.side j ∧
    (A.data (A.row j).book).tip (A.row j).a = (A.row j).y ∧
    (A.data (A.row j).book).want (A.row j).a = A.sign j :=
  ⟨A.at_row j hv A.side (fun _ => false), A.at_row j hv (fun j => (A.row j).y) Prod.snd,
   A.at_row j hv A.sign (fun _ => false)⟩

theorem demand : demandAt (A.data (A.row j).book) (A.row j).a = (A.row j).demand := by
  rw [demandAt,(A.seen j hv).1]
  rcases A.orientation j hv with ⟨hs,hb,_⟩|⟨hs,hb,_⟩ <;>
    simp [hs,data,Nomination.demand,hb]

theorem user : C.UseOn (A.data (A.row j).book) (A.row j).a := by
  rw [UseOn,(A.seen j hv).1]
  rcases A.orientation j hv with ⟨hs,hb,hx⟩|⟨hs,hb,hx⟩ <;>
    simpa only [hs,Bool.false_eq_true,↓reduceIte,hb,hx,data] using (A.row j).use

theorem probe (hp : (A.row j).role.conditional) :
    C.ProbeOn (A.data (A.row j).book) (A.row j).a := by
  obtain ⟨hs,ht,hw⟩ := A.seen j hv
  rw [ProbeOn,hs,ht,hw]
  rcases A.orientation j hv with ⟨hs,hb,hx⟩|⟨hs,hb,hx⟩ <;>
    simpa only [sign,hs,Bool.false_eq_true,Bool.not_not,↓reduceIte,hb,hx,data] using
      (A.row j).probe hp

theorem free (hp : ¬(A.row j).role.conditional) :
    C.FreeUse (A.data (A.row j).book) (A.row j).a :=
  ⟨A.user j hv,by rw [A.demand j hv]; exact (A.row j).free hp⟩

theorem late (hp : (A.row j).role = .late) :
    C.MixedOn (A.data (A.row j).book) (A.row j).a (A.row j).y (A.row j).w (A.sign j) := by
  refine ⟨A.free j hv (by simp [hp,TicketRole.conditional]),?_⟩
  rw [(A.seen j hv).1]
  rcases A.orientation j hv with ⟨hs,hb,hx⟩|⟨hs,hb,hx⟩ <;>
    simpa only [sign,hs,Bool.false_eq_true,Bool.not_not,↓reduceIte,hb,hx,data] using
      (A.row j).late hp

theorem prime (hp : (A.row j).role = .prime) (hq : (A.row j).paired = true) :
    C.IndividualOn (A.data (A.row j).book) (A.row j).a (A.row j).y (A.sign j) := by
  refine ⟨A.free j hv (by simp [hp,TicketRole.conditional]),?_⟩
  rw [(A.seen j hv).1]
  rcases A.orientation j hv with ⟨hs,hb,hx⟩|⟨hs,hb,hx⟩ <;>
    simpa only [sign,hs,Bool.false_eq_true,Bool.not_not,↓reduceIte,hb,hx,data] using
      (A.row j).individual hp hq

end TicketSheet


end
end Tuza.ColorPlan

