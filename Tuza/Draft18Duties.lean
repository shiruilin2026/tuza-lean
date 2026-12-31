import Tuza.Draft18U

/-! # Short-spoke duties before the final sum

At the time the Section 22 comparison is invoked, the output purchases
are not yet available. We therefore prove that each active short
contact is protected by either a stable prior purchase or a required
row on the common sheet. These are precisely the first two alternatives
of the duties used by the Section 22 comparison.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open Tuza.Requests (act)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {j : J} {A : C.TicketSheet J} {U : A.Reserve}
    {X : C.MarkBuy} {σ : C.B → Fin 3} {c : V → Bool} {b : Bool}
    {u v x z : V} {e f g p r t d : Sym2 V} {T : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F)

namespace TicketSheet

def Duty18 (A : C.TicketSheet J) (U : A.Reserve) (X : C.MarkBuy)
    (b : Bool) (σ : C.B → Fin 3) (c : V → Bool) (T : Finset (Sym2 V)) : Prop :=
  A.safe U X b σ c T ∨ ∃ j, T = (A.row j).contact ∧ (A.row j).required b c

theorem Duty18.route (H : A.Duty18 U X b σ c T) {R : Prop} :
    A.safe U X b σ c T ∨
      (∃ j, T = (A.row j).contact ∧ (A.row j).required b c) ∨ R :=
  H.imp_right Or.inl

theorem Duty18.red (he : e ∉ extended G F) (ht : e ∈ T) (hx : e ∈ X b σ c) :
    A.Duty18 U X b σ c T := by
  left
  cases b
  · exact not_disjoint_iff.mpr ⟨_,ht,hx⟩
  refine ⟨e,ht,hx,?_⟩
  intro j _ hu
  obtain ⟨D,hD,hm⟩ := (A.row j).single
  exact (he (mem_union_left _ (IsFeasible.single_sub hD (hu ▸ hm)))).elim

theorem Duty18.basic (he : C.BasicSpoke e T) (ht : e ∈ T) (hx : e ∈ X b σ c) :
    A.Duty18 U X b σ c T := by
  left
  cases b
  · exact not_disjoint_iff.mpr ⟨_,ht,hx⟩
  exact ⟨e,ht,hx,fun _ _ _ => .inr he⟩

theorem Duty18.demand (hv : IsFeasible (triangles G) F) (hd : A.Separate)
    (E : (A.row j).Conditional18 e p t g f) (hx : e ∈ X b σ c) :
    A.Duty18 U X b σ c {e,p,t} := by
  rw [← E.contact]
  rw [← E.demand] at hx
  left
  cases b
  · exact not_disjoint_iff.mpr ⟨_,(A.row j).mem_demand,hx⟩
  refine ⟨_,(A.row j).mem_demand,hx,?_⟩
  intro k hk he
  obtain rfl := same18 hv hd hk.1 E.role he
  exact .inl rfl

theorem Duty18.required (E : (A.row j).Conditional18 e p t g f)
    (hp : act e p c) (hn : ¬act g f c) : A.Duty18 U X b σ c {e,p,t} :=
  .inr ⟨j,E.contact.symm,E.required b c hp hn⟩

end TicketSheet

open TicketSheet (Duty18)

include h in
theorem NamedSpoke.duties18 (B : C.NamedSpoke e f r) (hd : A.Separate)
    (hr : (A.row j).Conditional18 g p t e f) (either : e = g ∨ r = t)
    (hx : direct18 e f r g p c ⊆ X b σ c) (U : A.Reserve) :
    (act e f c → A.Duty18 U X b σ c {e,f,r}) ∧
    (act g p c → A.Duty18 U X b σ c {g,p,t}) := by
  by_cases ha : act e f c
  case neg => exact ⟨fun hh => (ha hh).elim,fun hh => Duty18.required hr hh ha⟩
  by_cases hj : e = g ∧ act g p c
  · have he : e ∈ X b σ c := hx (by rw [direct18,ite_eq_left ha,ite_eq_left hj]; simp)
    refine ⟨fun _ => Duty18.basic B.basic (mem_insert_self _ _) he,fun _ =>
      Duty18.demand h.feasible hd hr ?_⟩
    rw [← hj.1]
    exact he
  have he : r ∈ X b σ c := hx (by rw [direct18,ite_eq_left ha,ite_eq_right hj]; simp)
  refine ⟨fun _ => Duty18.red B.red (by simp) he,?_⟩
  intro hp
  have hrt := either.resolve_left (fun he => hj ⟨he,hp⟩)
  exact Duty18.red B.red (by simp [hrt]) he

namespace ThirdSpoke

include h in
theorem duties18 {P : C.TicketSite (tri u v x)} (H : C.ThirdSpoke u v x z d)
    (L : Linked18 C u v x z p t P) (hd : A.Separate)
    (hs : ∀ i, ∃ j, A.row j = P.request i)
    (hx : short18 u v x z p c ⊆ X b σ c) (U : A.Reserve) :
    (act s(v,x) s(v,z) c → A.Duty18 U X b σ c {s(v,x),s(v,z),s(x,z)}) ∧
    (act s(u,x) s(u,z) c → A.Duty18 U X b σ c {s(u,x),s(u,z),s(x,z)}) ∧
    (act s(v,x) p c → A.Duty18 U X b σ c {s(v,x),p,t}) := by
  obtain ⟨i,hi⟩ := L.shared
  obtain ⟨j,hj⟩ := hs i
  rw [← hj] at hi
  obtain ⟨k,hk⟩ := L.short
  obtain ⟨l,hl⟩ := hs k
  rw [← hl] at hk
  by_cases ha : act s(v,x) s(v,z) c
  case neg =>
    exact ⟨fun hh => (ha hh).elim,fun hh => Duty18.required hi hh ha,
      fun hh => Duty18.required hk hh ha⟩
  have he : act s(v,x) p c → s(v,x) ∈ X b σ c := by
    intro hp
    apply hx
    simp only [short18,shortSpoke,ite_eq_left ha,ite_eq_left hp]
    split <;> simp
  have hr : act s(u,x) s(u,z) c ∨ ¬act s(v,x) p c → s(x,z) ∈ X b σ c := by
    intro hp
    apply hx
    simp only [short18,shortSpoke,ite_eq_left ha]
    split
    · rename_i hf
      simp [hp.resolve_right (not_not.mpr hf)]
    simp
  refine ⟨fun _ => ?_,fun hh => ?_,fun hh => Duty18.demand h.feasible hd hk (he hh)⟩
  · by_cases hp : act s(v,x) p c
    · exact Duty18.basic (H.spoke18 h) (mem_insert_self _ _) (he hp)
    exact Duty18.red H.red.out (by simp) (hr (.inr hp))
  exact Duty18.red H.red.out (by simp) (hr (.inl hh))

end ThirdSpoke
end
end Tuza.ColorPlan
