import Tuza.MultipleDualHome

/-! # Two-branch long requests with either a direct or a conditional purchase (§16) -/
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


namespace MultipleLengths
variable (A : C.MultipleLengths u v x) (hg : C.fullTriangles s(u,v) = ∅)
include A hg

variable (ho : C.exteriorBases s(v,x) = ∅) (hn : (C.fullTriangles s(v,x)).card ≤ 3)
include h ho hn

theorem dual_direct (K : C.BlockKit)
    (hp : lengthPrice C s(u,x) + 11/2 + 72 * rate (1 + (C.exteriorBases s(u,x)).card) +
      P ≤ 86) :
    K.DuoPlan (tri u v x) (fun _ T => T ∈ C.basicTriangles s(v,x)) P := by
  have hu : C.basicTriangles s(u,x) ∪ C.exteriorBases s(u,x) ⊆ C.fullTriangles s(u,x) :=
    union_subset (C.basic_sub_full _) (fun _ ht =>
      base_sub_full h.feasible C _ (mem_exteriorBases.mp ht).1)
  obtain ⟨Z,hz,hfee,hd⟩ := duo_purchase h.feasible A.single (A.arms h).2.1 hu
  have hcost := hfee.trans (mul_le_mul_of_nonneg_left
    (duo_rate (card_union_le _ _)) (by norm_num))
  rw [A.short] at hcost
  refine A.dual_home h hg ho hn K (TicketSite.nil C A.single)
    (fun j => (notMem_empty _ j.property).elim) Z hz ?_ ?_
  · intro σ c T k I hu hd'
    have hy := (I.at_outer h.feasible hu).1
    exact (hd K σ c T (mem_union.mpr (hy.imp I.basic I.option)) hu hd').elim
  rw [TicketSite.nil_fee]
  linarith only [hp,hcost]

theorem dual_spoke (K : C.BlockKit) (B : C.Primary s(u,x) p r) (hb : C.OrdinarySpoke p)
    (hp : lengthPrice C s(u,x) + 11/2 + 18 + (C.exteriorBases s(u,x)).card * (5:ℚ) +
      P ≤ 86) :
    K.DuoPlan (tri u v x) (fun _ T => T ∈ C.basicTriangles s(v,x)) P := by
  obtain ⟨R,hr,hfee,hd⟩ := conditional_site h.feasible A.single (A.spoke_users h B hb)
  let Z : (V → Bool) → Edges V := fun c => if act s(u,x) p c then {s(u,x)} else ∅
  have hz : Cut.Reads 21 Z := ((act_local s(u,x) p).by_one Z
    (fun c t he => if_congr (iff_of_eq he) rfl rfl)).mono (by decide)
  have hm : 72 * (𝔼 c, ((Z c).card : ℚ)) = 18 := by
    have hh (c) : ((Z c).card : ℚ) = bit (act s(u,x) p c) := by
      by_cases hx : act s(u,x) p c <;> simp [Z,hx]
    simp_rw [hh]
    change 72 * mass (act s(u,x) p) = _
    rw [Tuza.Requests.activation B.triangle]; norm_num
  refine A.dual_home h hg ho hn K R hr Z hz ?_ ?_
  · intro σ c T k I hu hdis
    have hi : ¬act s(u,x) p c := fun H => disjoint_left.mp hdis I.demand_mem (by simp [Z,H])
    rcases (I.at_outer h.feasible hu).1 with hx|hx
    · obtain rfl := B.singleton A.short (I.basic hx)
      exact False.elim (hi (BlockKit.unpaid_act hu I.2.2.2.1 B.trial.blue))
    exact hd K σ c T (I.option hx) hu hi
  rw [hm,hfee]
  linarith only [hp]

end MultipleLengths

namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}

open MultipleLengths
variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅) (hs : X.ScarceOpposite i)
    (ho : C.exteriorBases s(v,x) = ∅) (hn : (C.fullTriangles s(v,x)).card ≤ 3)
include he A hg hs h hinj ho hn

theorem dual_charge
    (hp : ∀ T R, C.basicTriangles s(v,x) = {T,R} → T ≠ R →
      lengthPrice C s(u,x) + 11/2 + 72 * rate (1 + (C.exteriorBases s(u,x)).card) +
        X.outerPrice D i T R ≤ 86 ∨
      ∃ p r, C.Primary s(u,x) p r ∧ C.OrdinarySpoke p ∧
        lengthPrice C s(u,x) + 11/2 + 18 + (C.exteriorBases s(u,x)).card * (5:ℚ) +
          X.outerPrice D i T R ≤ 86) :
    X.MarkClaim K P D L i 86 := by
  obtain ⟨T,R,Y,Z,hl,H⟩ := list_payment h A.single (A.arms h).1 A.two
  have ht : T ∈ C.basicTriangles s(v,x) := by rw [hl]; simp
  have hr : R ∈ C.basicTriangles s(v,x) := by rw [hl]; simp
  have hopen (U) (hu : U ∈ C.basicTriangles s(v,x)) : OpenTriad G F U := by
    obtain ⟨_,_,_,t,hout,rfl⟩ := C.mem_basicTriangles.mp hu
    exact ⟨t,by simp,hout⟩
  refine X.outer_finish_pair h hinj K P D L H (by rw [he]; exact A.partners h ht)
    (by rw [he]; exact A.partners h hr) (hopen T ht) (hopen R hr) hs ?_
  rw [he,←hl]
  rcases hp T R hl H.distinct with hp|⟨p,r,B,hb,hp⟩
  · exact A.dual_direct h hg ho hn K hp
  exact A.dual_spoke h hg ho hn K B hb hp

end RegularIndex
end
end Tuza.ColorPlan
