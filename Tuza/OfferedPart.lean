import Tuza.DuoPlan
import Tuza.ThirdPrice
import Tuza.ThirdLists

/-! # Direct payments for a specified set of contacts (§§16–17) -/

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
  {U W : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}

namespace BlockKit

def OfferedPart (K : C.BlockKit) (U : Bool → Edges V → Prop) (P : ℚ) (N : ℕ) :=
  ∃ A : C.MarkBuy, markBill (C := C) A ≤ P ∧ (∀ σ, Cut.Reads N (A true σ)) ∧
    ∀ coin σ c T, ¬K.secured coin σ c T → Disjoint T (A coin σ c) → ¬ U coin T

namespace OfferedPart

theorem pair (A : K.OfferedPart U P N) (B : K.OfferedPart W Q M) :
    K.OfferedPart (fun b T => U b T ∨ W b T) (P + Q) (N + M) := by
  obtain ⟨A,hA,ha,H⟩ := A
  obtain ⟨B,hB,hb,L⟩ := B
  refine ⟨fun b σ c => A b σ c ∪ B b σ c, (MarkBuy.union_bound (C := C) A B).trans
    (add_le_add hA hB), fun σ => (ha σ).binary (hb σ),?_⟩
  intro b σ c T hu hd hv
  exact hv.elim (H b σ c T hu (hd.mono_right subset_union_left))
    (L b σ c T hu (hd.mono_right subset_union_right))

theorem one (E : Bool → Event V) (x : Sym2 V)
    (hp : 72 * mass (E true) + 44 * mass (E false) ≤ P) (hn : Cut.Reads N (E true))
    (hc : ∀ coin σ c T, ¬ K.secured coin σ c T → U coin T → x ∈ T ∧ E coin c) :
    K.OfferedPart U P N := by
  let A : C.MarkBuy := fun b _ c => if E b c then {x} else ∅
  have he (b σ c) : ((A b σ c).card : ℚ) = bit (E b c) := by
    by_cases h : E b c <;> simp [A,h]
  refine ⟨A,?_,fun σ => hn.by_one _ (fun c t he => if_congr (iff_of_eq he) rfl rfl),?_⟩
  · simp only [markBill, he, Fintype.expect_const]
    exact hp
  intro coin σ c T hu hd hv
  obtain ⟨hx,hh⟩ := hc coin σ c T hu hv
  exact disjoint_left.mp hd hx (by simp [A,hh])

theorem blue (he : e ∈ C.blue) (hg : e ∈ G.edgeSet) :
    K.OfferedPart (fun _ T => e ∈ T) 58 2 := by
  refine one (fun _ => crossing e) e ?_ ((Cut.Reads.same e).map (· = false)) ?_
  · have hm : mass (crossing e) = 1/2 := by
      rw [mass, ← Cut.edge_half hg false]
      refine expect_congr rfl fun c _ => ?_
      cases hx : Cut.same c e <;> simp [bit,crossing,hx]
    rw [hm]
    norm_num
  intro b σ c T hu ht
  exact ⟨ht,Bool.eq_false_iff.mpr fun h' => hu ⟨e,ht,.inl ⟨he,h'⟩⟩⟩

theorem heads (ht : {e,a,r} ∈ triangles G) (he : e ∈ C.blue) (ha : a ∈ C.blue) :
    K.OfferedPart (fun b T => b = true ∧ T = {e,a,r}) 18 4 := by
  refine one (fun b => if b then act e a else fun _ => False) e ?_ (act_local _ _) ?_
  · simp only [↓reduceIte,Bool.false_eq_true,Tuza.Requests.activation ht]
    norm_num [mass]
  rintro _ σ c _ hu ⟨rfl,rfl⟩
  exact ⟨by simp,BlockKit.unpaid_act hu he ha⟩

theorem tails (ht : {e,a,r} ∈ triangles G) (he : e ∈ C.blue) (ha : a ∈ C.blue) :
    K.OfferedPart (fun b T => b = false ∧ T = {e,a,r}) 11 0 := by
  refine one (fun b => if b then fun _ => False else act e a) e ?_ (.const _) ?_
  · simp only [↓reduceIte,Bool.false_eq_true,Tuza.Requests.activation ht]
    norm_num [mass]
  rintro _ σ c _ hu ⟨rfl,rfl⟩
  exact ⟨by simp,BlockKit.unpaid_act hu he ha⟩

theorem two (he : e ∈ C.blue) (ha : a ∈ C.blue) (hb : b ∈ C.blue)
    (ht : {e,a,r} ∈ triangles G) (hu : {e,b,s} ∈ triangles G)
    (hr : C.Red r) (hs : C.Red s) (hf : IsFeasible (triangles G) F) :
    K.OfferedPart (fun _ T => T = {e,a,r} ∨ T = {e,b,s}) (87/2) 8 := by
  refine one (fun _ c => act e a c ∨ act e b c) e ?_ ((act_local _ _).pair
    (act_local _ _) Or) ?_
  · have D : C.Tests e {a,b} := by
      intro p hp
      rw [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl
      · exact ⟨ha,_,hr,ht⟩
      exact ⟨hb,_,hs,hu⟩
    have hh := longTake_bound hf (triangle_subset_edges G ht (by simp : e ∈ _)) D
    have hh' : 1/8 ≤ halfPow (({a,b} : Finset _).card + 1) :=
      le_trans (by decide +kernel : (1/8 : ℚ) ≤ halfPow 3)
        (Credits.halfPow_anti (Nat.add_le_add_right card_le_two _))
    have hh'' : longTake e {a,b} = fun c => act e a c ∨ act e b c := by
      funext c
      simp [longTake,act]
    rw [hh''] at hh
    linarith only [hh,hh']
  rintro coin σ c T H (rfl|rfl)
  · exact ⟨by simp,.inl (BlockKit.unpaid_act H he ha)⟩
  exact ⟨by simp,.inr (BlockKit.unpaid_act H he hb)⟩

theorem common (ht : {e,a,r} ∈ triangles G) (hu : {f,b,r} ∈ triangles G)
    (hne : ({e,a,r} : Edges V) ≠ {f,b,r}) (he : e ∈ C.blue) (ha : a ∈ C.blue)
    (hf : f ∈ C.blue) (hb : b ∈ C.blue) (full : Bool) :
    K.OfferedPart (fun coin T => (coin = false ∨ full = true) ∧
      (T = {e,a,r} ∨ T = {f,b,r})) (if full then 87/2 else 33/2) 8 := by
  let E := fun c => act e a c ∨ act f b c
  refine one (fun coin => if coin && !full then fun _ => False else E) r ?_ ?_ ?_
  · have hE : mass E = 3/8 := Tuza.Requests.either ht hu hne
    cases full <;> simp only [Bool.not_true,Bool.not_false,Bool.false_and,Bool.true_and,
      Bool.false_eq_true,↓reduceIte,hE] <;> norm_num [mass]
  · cases full
    · exact .const _
    exact (act_local _ _).pair (act_local _ _) Or
  rintro coin σ c _ H ⟨hc,hT⟩
  have hx : (coin && !full) = false := by rcases hc with rfl|rfl <;> simp
  rw [hx]
  rcases hT with rfl|rfl
  · exact ⟨by simp,.inl (BlockKit.unpaid_act H he ha)⟩
  exact ⟨by simp,.inr (BlockKit.unpaid_act H hf hb)⟩

end OfferedPart
end BlockKit
end
end Tuza.ColorPlan
