import Tuza.ShortOrders

/-! # Actual uncovered obligation test in class K (§15) -/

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
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


def urgent (C : ColorPlan G F) (f e a r : Sym2 V) : Event V := fun c =>
  ∃ b t, {f,b,t} ∈ C.longObligations f r ∧ b ∈ C.blue ∧ t ∉ extended G F ∧
    act f b c ∧ (t = r → ¬act e a c)

/-- Pay the short red on heads and take the long demand only when
required. On tails take the two demands separately. -/
def shortLong (C : ColorPlan G F) (f e a r : Sym2 V) (coin : Bool) (selected : Prop)
    (c : V → Bool) : Finset (Sym2 V) :=
  (if act e a c then {if coin then r else e} else ∅) ∪
    (if (if coin = true ∧ selected then C.urgent f e a r c else crossing f c)
      then {f} else ∅)

theorem shortLong_act (c : V → Bool) (selected : Prop) (coin : Bool) (ha : act e a c) :
    ¬Disjoint {e,a,r} (C.shortLong f e a r coin selected c) := by
  refine not_disjoint_iff.mpr ⟨if coin then r else e,?_,mem_union_left _ ?_⟩
  · cases coin <;> simp
  simp [ha]

theorem shortLong_cross {c : V → Bool} {selected : Prop} {coin : Bool}
    (hc : Cut.same c f = false) (hn : coin = false ∨ ¬selected) :
    f ∈ C.shortLong f e a r coin selected c := by
  refine mem_union_right _ ?_
  rcases hn with h|h <;> simp [h,crossing,hc]

theorem shortLong_obligation {c : V → Bool} {selected : Prop} {coin : Bool}
    (ho : {f,b,t} ∈ C.longObligations f r) (hb : b ∈ C.blue) (ht : t ∉ extended G F)
    (hu : act f b c) :
    ¬Disjoint {f,b,t} (C.shortLong f e a r coin selected c) := by
  by_cases hq : coin = true ∧ selected
  case neg =>
    refine not_disjoint_iff.mpr ⟨f,by simp,shortLong_cross hu.1 ?_⟩
    cases coin <;> simp_all
  obtain ⟨rfl,hq⟩ := hq
  by_cases hA : t = r ∧ act e a c
  · refine not_disjoint_iff.mpr ⟨r,by simp [hA.1],mem_union_left _ ?_⟩
    simp [hA.2]
  have he : C.urgent f e a r c := ⟨b,t,ho,hb,ht,hu,fun he ha => hA ⟨he,ha⟩⟩
  exact not_disjoint_iff.mpr ⟨f,by simp,mem_union_right _ (by simp [hq,he])⟩

namespace ShortSpoke
variable (A : C.ShortSpoke S f e a r i)
include A h

theorem urgent_bound (ho : {f,b,t} ∈ C.longObligations f r)
    (ht : {f,b,t} ∈ triangles G) (hout : t ∉ extended G F) :
    mass (C.urgent f e a r) ≤ if r = t then 1/8 else 1/4 := by
  have hm : mass (C.urgent f e a r) ≤ mass (fun c => act f b c ∧ (t = r → ¬act e a c)) := by
    apply mass_le
    rintro c ⟨p,q,hU,hp,hq,hc,hn⟩
    have he := card_le_one.mp (A.long_unique h) _ ho _ hU
    have ht' : t ∈ ({f,p,q} : Finset _) := by rw [← he]; simp
    have hf := mem_union_left (supplement G F) (IsFeasible.single_sub A.single A.first)
    have hp' := mem_union_left (supplement G F) (in_old_support (mem_sdiff.mp hp).1)
    rw [mem_insert,mem_insert,mem_singleton] at ht'
    obtain rfl := (ht'.resolve_left (ne_of_mem_of_not_mem hf hout).symm).resolve_left
      (ne_of_mem_of_not_mem hp' hout).symm
    obtain rfl := partner_of_same_red ht (show {f,p,t} ∈ triangles G by rw [← he]; exact ht)
    exact ⟨hc,hn⟩
  by_cases he : r = t
  · subst t
    have hn : ({f,b,r} : Finset _) ≠ {e,a,r} := by
      intro hh
      have hf : f ∈ ({e,a,r} : Finset _) := by rw [← hh]; simp
      rw [mem_insert,mem_insert,mem_singleton] at hf
      exact ne_of_mem_of_not_mem (IsFeasible.single_sub A.single A.first)
        (show r ∉ occupied F from fun hh => A.outer (mem_union_left _ hh))
        ((hf.resolve_left A.diff).resolve_left (A.side_contact.miss h.feasible A.single A.first))
    simpa [Tuza.Requests.sole ht A.triangle hn] using hm
  rw [ite_eq_right he,← Tuza.Requests.activation ht]
  exact hm.trans (mass_le fun _ hx => hx.1)

omit A h in
theorem urgent_empty (hh : ¬(C.longObligations f r).Nonempty) :
    mass (C.urgent f e a r) = 0 := by
  have hn (c) : ¬C.urgent f e a r c := by rintro ⟨b,t,ht,_⟩; exact hh ⟨_,ht⟩
  simp [mass,hn,bit]

theorem shortLong_mean (coin : Bool) (selected : Prop) :
    (𝔼 c, ((C.shortLong f e a r coin selected c).card : ℚ)) ≤
      1/4 + (if coin = true ∧ selected then mass (C.urgent f e a r) else 1/2) := by
  have hf := triangle_subset_edges G ((h.feasible.valid _ A.single).subset (mem_singleton_self _)) A.first
  have hm : mass (crossing f) = 1/2 := by
    rw [← Cut.edge_half hf false]
    apply expect_congr rfl
    intro c _
    cases hh : Cut.same c f <;> simp [mass,crossing,bit,hh]
  rw [← Tuza.Requests.activation A.triangle,← hm]
  have hi : (if coin = true ∧ selected then mass (C.urgent f e a r) else mass (crossing f)) =
      mass (fun c => if coin = true ∧ selected then C.urgent f e a r c else crossing f c) := by
    split <;> simp_all only
  rw [hi,mass,mass,← expect_add_distrib]
  apply expect_le_expect
  intro c _
  refine le_trans (Nat.cast_le (α := ℚ) |>.mpr (card_union_le _ _)) ?_
  rw [Nat.cast_add]
  by_cases h₁ : act e a c <;>
    by_cases h₂ : (if coin = true ∧ selected then C.urgent f e a r c else crossing f c) <;>
      simp [h₁,h₂,bit]

end ShortSpoke
end
end Tuza.ColorPlan
