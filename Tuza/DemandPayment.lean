import Tuza.SitePayment
import Tuza.RegularLocal

/-! # Direct activation payments at a single

Keep just the tests at indispensable contacts with a red not already
covered by the block rules. Very long lists may always pay the crossing.
The resulting cost depends on the two actual lengths for heads and tails.
-/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f g r k : Sym2 V} {a x y u : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {K : C.BlockKit} {b : Bool} {c : V → Bool} {σ : C.B → Fin 3}

open Credits

def NeedsPayment (C : ColorPlan G F) (b : Bool) (r : Sym2 V) :=
  r ∉ extended G F ∨ (b = false ∧ ∃ i : C.B,
    r ∈ C.zone i.val ∧ blockInputs G (F \ C.B) i.val = ∅)

theorem red_unpaid (h : IsFeasible (triangles G) F)
    (hr : C.Red r) (hc : Cut.same c r = true) (hn : r ∉ K.buy b σ c) :
    C.NeedsPayment b r := by
  rcases hr with he|hm
  · exact .inl he
  cases b
  case true => exact False.elim (hn (K.paid_head h σ hm hc))
  obtain ⟨i,hb,hi⟩ := C.inBlock _ hm
  have hz : r ∈ C.zone i := by rw [zone,ite_eq_left hb]; exact hi
  let j : C.B := ⟨i,hb⟩
  exact .inr ⟨rfl,j,hz,by_contra fun he => hn (K.paid_input h σ (i := j) hz hc he)⟩

def partners (C : ColorPlan G F) (S : Edges V) (e : Sym2 V) (b : Bool) :=
  C.blue.filter fun f => ∃ r, C.Red r ∧ C.NeedsPayment b r ∧ {e,f,r} ∈ triangles G ∧
    ¬ C.Dispensable S {e,f,r}

theorem partner_tests : C.Tests e (C.partners S e b) := by
  intro f hf
  obtain ⟨hf,r,hr,_,ht,_⟩ := mem_filter.mp hf
  exact ⟨hf,r,hr,ht⟩

def onDemand (e : Sym2 V) (A : Edges V) (c : V → Bool) : Edges V :=
  if Cut.same c e = false ∧ (5 < A.card ∨ ¬ Pass e A c) then {e} else ∅

def rate (n : ℕ) : ℚ := if 5 < n then 1/2 else (1 - halfPow n)/2

theorem onDemand_mean {A : Edges V} (D : C.Tests e A) (hf : IsFeasible (triangles G) F)
    (he : e ∈ G.edgeSet) :
    (𝔼 c, ((onDemand e A c).card : ℚ)) ≤ rate A.card := by
  have hm : (𝔼 c, ((onDemand e A c).card : ℚ)) +
      (𝔼 c, bit (¬ 5 < A.card ∧ Pass e A c)) = 1/2 := by
    rw [← expect_add_distrib,← Cut.edge_half he false]
    apply expect_congr rfl
    intro c _
    by_cases h : Cut.same c e = false
    · by_cases hh : 5 < A.card
      · simp [onDemand,h,hh,bit]
      by_cases hp : Pass e A c <;> simp [onDemand,h,hh,hp,bit]
    have hp : ¬Pass e A c := fun hp => h hp.1
    simp [onDemand,h,hp,bit]
  unfold rate
  split
  next hn => simp [hn,bit] at hm; simpa using hm.le
  next hn =>
    simp only [hn,not_false_eq_true,true_and] at hm
    have H := D.chance hf he
    rw [halfPow_succ] at H
    linarith only [hm,H]

def direct (C : ColorPlan G F) (S : Edges V) (b : Bool) (c : V → Bool) :=
  S.biUnion fun e => onDemand e (C.partners S e b) c

theorem direct_hits (hf : IsFeasible (triangles G) F) (I : C.Incidence S T e k)
    (hd : ¬ C.Dispensable S T) (hn : ¬ K.secured b σ c T) :
    ¬ Disjoint T (C.direct S b c) := by
  have hec := (I.unpaid hn).1
  obtain ⟨ht,_,hes,_,f,hf',r,hr,_,rfl⟩ := I
  have hfc : Cut.same c f = false :=
    Bool.eq_false_iff.mpr (fun hh => hn ⟨f,by simp,.inl ⟨hf',hh⟩⟩)
  have hrc := Trial.red_same ht hec hfc
  have hm := red_unpaid hf hr hrc (K := K) (b := b) (σ := σ)
    (fun hh => hn ⟨r,by simp,.inr hh⟩)
  have hp : f ∈ C.partners S e b := mem_filter.mpr ⟨hf',r,hr,hm,ht,hd⟩
  have hh : ¬Pass e (C.partners S e b) c := fun hx => by
    have := hx.2 f hp
    simp [hfc] at this
  refine not_disjoint_iff.mpr ⟨e,by simp,mem_biUnion.mpr ⟨e,hes,?_⟩⟩
  simp [onDemand,hec,hh]

theorem direct_mean (hf : IsFeasible (triangles G) F) (hs : {S} ∈ F) (b : Bool) :
    (𝔼 c, ((C.direct S b c).card : ℚ)) ≤ ∑ e ∈ S, rate (C.partners S e b).card := by
  have hh : (𝔼 c, ((C.direct S b c).card : ℚ)) ≤ 𝔼 c,
      ∑ e ∈ S, ((onDemand e (C.partners S e b) c).card : ℚ) :=
    expect_le_expect fun c _ => by unfold direct; exact_mod_cast card_biUnion_le
  rw [expect_sum_comm] at hh
  exact hh.trans (sum_le_sum (fun e he => onDemand_mean partner_tests hf
    (triangle_subset_edges G ((hf.valid _ hs).subset (mem_singleton_self _)) he)))

end
end Tuza.ColorPlan
