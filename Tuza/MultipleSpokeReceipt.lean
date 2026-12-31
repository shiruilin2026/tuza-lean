import Tuza.MultipleLights
import Tuza.DuoProbe

/-! # Conditional receipts on a demand with a unique basic spoke (§16) -/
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

variable (B : C.Primary s(u,x) p r) (hb : C.OrdinarySpoke p)
omit hg
include B hb h hinj

theorem spoke_no_outer : C.exteriorOptions s(v,x) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro q hq
  have H := mem_exteriorOptions.mp hq
  have J := mem_exteriorOptions.mp (A.shared_options h hinj hq)
  obtain ⟨hf,he,hef⟩ := A.arms h
  have hn : r ≠ q := by
    intro hh
    subst q
    exact C.basic_not_base h A.single he ⟨B.outer,_,B.partner,B.triangle⟩ J.2
  obtain ⟨S,hS,_,hp⟩ := C.base_loose_single h A.single hf he hef.symm H.2 B.partner
    (.inl ⟨B.outer,rfl⟩ : C.Tag r r) B.triangle hn
  exact hb.off_single hS hp

omit hinj in
theorem spoke_users : ∀ T ∈ C.exteriorBases s(u,x), C.ConditionalUser (tri u v x) T s(u,x) p := by
  intro T ht
  obtain ⟨ht,k,hk,hout⟩ := mem_exteriorBases.mp ht
  obtain ⟨ht,b,d,s,H,_,rfl⟩ := C.mem_baseTriangles.mp ht
  have he := (A.arms h).2.1
  have hn := mem_union_left (supplement G F) (IsFeasible.single_sub A.single he)
  have hn' := mem_union_left (supplement G F) (in_old_support (core_subset _ H.base_core))
  rw [mem_insert,mem_insert,mem_singleton] at hk
  obtain rfl := (hk.resolve_left (ne_of_mem_of_not_mem hn hout).symm).resolve_left
    (ne_of_mem_of_not_mem hn' hout).symm
  have hu : C.NamedSpoke s(u,x) p r := ⟨⟨_,A.single,he⟩,hb,B.outer,B.triangle⟩
  have hf : C.ExteriorOption s(u,x) k := ⟨hout,b,d,k,H,.inl ⟨hout,rfl⟩,.inl hout,ht⟩
  exact hu.conditional h.feasible A.single he he hf ht (.inl rfl)
    (fun _ hd => B.singleton A.short hd.basic) (fun hh => False.elim (hh rfl))

include hg
theorem probe_plan (K : C.BlockKit)
    (hp : tailPrice C s(v,x) s(u,x) + 18 + (C.exteriorBases s(u,x)).card * (5:ℚ) + P ≤ 86) :
    K.DuoPlan (tri u v x) (RegularIndex.headSet (C.basicTriangles s(v,x))) P := by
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
  refine BlockKit.DuoPlan.make (A.home h hinj hg K) R hr Z hz ?_ ?_
  · intro σ c T e k I _ hn hdis
    have hx := (I.at_outer h.feasible hn).1
    rcases where_paid hg I with rfl|rfl
    · have hi : ¬act s(u,x) p c := fun H => disjoint_left.mp hdis I.demand_mem (by simp [Z,H])
      rcases hx with hx|hx
      · obtain rfl := B.singleton A.short (I.basic hx)
        exact False.elim (hi (BlockKit.unpaid_act hn I.2.2.2.1 B.trial.blue))
      exact .inl (hd K σ c T (I.option hx) hn hi)
    rcases hx with hx|hx
    · exact .inr ⟨rfl,I.basic hx⟩
    have hx' := mem_exteriorOptions.mpr hx
    rw [A.spoke_no_outer h hinj B hb] at hx'
    exact False.elim (notMem_empty _ hx')
  rw [hm,hfee]
  linarith

end MultipleLengths
end
end Tuza.ColorPlan
