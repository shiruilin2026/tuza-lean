import Tuza.Draft18Site

/-! # Actual protection of both uses, including the reciprocal adjustment

The receiving sheet may also contain arbitrary other nominations and
paired requests. The short purchase, each ticket, and the switched
spoke are evaluated on the same cut.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open Tuza.Requests (Hits act)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {i : C.release} {j k : J}
    {A : C.TicketSheet J} {h : IsOptimal (triangles G) F} {U : A.Reserve}
    {ι : Type*} [Fintype ι] {S : A.Assembly ι}
    {X Y : C.MarkBuy} {a q : C.MarkTally} {m : ℕ} {n : ℝ}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool}
    {u v w x y z : V} {e f g p r t d l : Sym2 V}

theorem Nomination.Conditional18.cover
    (E : (A.row j).Conditional18 e p r g f)
    (Z : S.Settled18 h U X a m n Y q) (hp : Simultaneous c e p) (hn : ¬Simultaneous c g f) :
    Hits (Y b σ c) {e,p,r} := by
  rw [← E.contact]
  exact not_disjoint_iff.mp (mt (fun hd => hd.symm) (Z.contact b σ c j (E.required b c hp hn)))

theorem Nomination.Conditional18.retain
    (E : (A.row j).Conditional18 e p r g f)
    (Z : S.Settled18 h U X a m n Y q) (hd : A.Separate) (hx : e ∈ X b σ c) :
    Hits (Y b σ c) {e,p,r} := by
  rw [← E.contact]
  rw [← E.demand] at hx
  exact not_disjoint_iff.mp (mt (fun hd => hd.symm) (Z.demand18 hd E.role hx))

namespace ThirdSpoke
variable {P : C.TicketSite (tri u v x)}
    (H : C.ThirdSpoke u v x z d) (L : Linked18 C u v x z p t P)
    (Z : S.Settled18 h U X a m n Y q)

include H L Z in
theorem cover18 (hd : A.Separate)
    (hs : ∀ i, ∃ j, A.row j = P.request i)
    (hx : short18 u v x z p c ⊆ X b σ c) :
    shortCovered s(v,x) s(v,z) s(u,x) s(u,z) p s(x,z) t c (Y b σ c) := by
  obtain ⟨i,hi⟩ := L.shared
  obtain ⟨j,hj⟩ := hs i
  rw [← hj] at hi
  obtain ⟨k,hk⟩ := L.short
  obtain ⟨l,hl⟩ := hs k
  rw [← hl] at hk
  by_cases ha : act s(v,x) s(v,z) c
  case neg =>
    exact ⟨fun hh => (ha hh).elim,fun hh => hi.cover Z hh ha,fun hh => hk.cover Z hh ha⟩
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
  refine ⟨fun _ => ?_,fun hh => ?_,fun hh => hk.retain Z hd (he hh)⟩
  · by_cases hp : act s(v,x) p c
    · exact not_disjoint_iff.mp (mt (fun hd => hd.symm) (Z.basic18 (H.spoke18 h)
        (mem_insert_self _ _) (he hp)))
    exact not_disjoint_iff.mp (mt (fun hd => hd.symm) (Z.red18 (T := {s(v,x),s(v,z),s(x,z)}) H.red.out (by simp) (hr (.inr hp))))
  exact not_disjoint_iff.mp (mt (fun hd => hd.symm) (Z.red18 (T := {s(u,x),s(u,z),s(x,z)}) H.red.out (by simp) (hr (.inl hh))))

end ThirdSpoke
end
end Tuza.ColorPlan
