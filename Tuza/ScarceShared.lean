import Tuza.ScarceTest

/-! # Joint tail payment for the two exterior lists

When both demands cross and just one shared red is active, buy
that red instead of the two demands. This one rule handles both
three and four options at X and the single red at P.
-/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


open Credits (bit halfPow)
open Tuza.Requests (act)
open Tickets (mass)
variable {c : V → Bool} {A B : Finset (Sym2 V)}

def sharedOnly (g m : Sym2 V) (W : Finset (Sym2 V)) (r : Sym2 V) (c : V → Bool) :=
  Cut.same c g = false ∧ Cut.same c m = false ∧ Cut.same c r = true ∧
    ∀ t ∈ W, Cut.same c t = true → t = r

def alone (g : Sym2 V) (A : Finset (Sym2 V)) (c : V → Bool) :=
  if redActive g A c then ({g} : Finset _) else ∅

def shareTail (g m : Sym2 V) (A B : Finset (Sym2 V)) (c : V → Bool) :=
  if hx : ∃ r ∈ A ∩ B, sharedOnly g m (A ∪ B) r c then {hx.choose}
  else alone g A c ∪ alone m B c

omit [Fintype V] in
theorem share_hit (hr : r ∈ A ∪ B) (hc : Cut.same c r = true)
    (he : (e = g ∧ r ∈ A) ∨ (e = m ∧ r ∈ B)) (hu : Cut.same c e = false) :
    e ∈ shareTail g m A B c ∨ r ∈ shareTail g m A B c := by
  unfold shareTail
  split
  · rename_i hx
    exact .inr (mem_singleton.mpr (hx.choose_spec.2.2.2.2 _ hr hc))
  left
  rcases he with ⟨rfl,ha⟩|⟨rfl,hb⟩
  · exact mem_union_left _ (by rw [alone,ite_eq_left ⟨hu,r,ha,hc⟩]; simp)
  exact mem_union_right _ (by rw [alone,ite_eq_left ⟨hu,r,hb,hc⟩]; simp)

omit [Fintype V] in
theorem share_card (g m : Sym2 V) (A B : Finset (Sym2 V)) (c : V → Bool) :
    ((shareTail g m A B c).card : ℚ) + ∑ r ∈ A ∩ B, bit (sharedOnly g m (A ∪ B) r c) ≤
      bit (redActive g A c) + bit (redActive m B c) := by
  unfold shareTail
  split
  · rename_i hx
    obtain ⟨hr,hg,hm,hy,hn⟩ := hx.choose_spec
    have h₁ : redActive g A c := ⟨hg,_,(mem_inter.mp hr).1,hy⟩
    have h₂ : redActive m B c := ⟨hm,_,(mem_inter.mp hr).2,hy⟩
    rw [sum_eq_single_of_mem _ hr]
    · simp [h₁,h₂,bit]
      split <;> norm_num
    intro t ht hne
    exact Credits.bit_no fun hs => hne (hn t (mem_union_left _ (mem_inter.mp ht).1) hs.2.2.1)
  rename_i hx
  have hu : ∀ r ∈ A ∩ B, bit (sharedOnly g m (A ∪ B) r c) = 0 :=
    fun r hr => Credits.bit_no fun hs => hx ⟨r,hr,hs⟩
  rw [sum_eq_zero hu,add_zero]
  have he (e : Sym2 V) (L : Finset (Sym2 V)) : ((alone e L c).card : ℚ) = bit (redActive e L c) := by
    by_cases ht : redActive e L c <;> simp [alone,ht]
  rw [← he,← he]
  exact_mod_cast card_union_le _ _

theorem share_cost (A B : Finset (Sym2 V)) (H : C.OuterList g A) (J : C.OuterList m B)
    (hf : IsFeasible (triangles G) F) (hg : g ∈ G.edgeSet) (hm : m ∈ G.edgeSet) :
    (𝔼 c, ((shareTail g m A B c).card : ℚ)) +
      ∑ r ∈ A ∩ B, mass (sharedOnly g m (A ∪ B) r) ≤
      (1 - halfPow A.card) / 2 + (1 - halfPow B.card) / 2 := by
  have hh := expect_le_expect (s := univ) (fun c _ => share_card g m A B c)
  rw [expect_add_distrib,expect_add_distrib,expect_sum_comm] at hh
  exact hh.trans (add_le_add (H.chance hf hg) (J.chance hf hm))

namespace Scarce
variable (D : C.Scarce S f g m)
include D h

theorem simultaneous (H : C.ExteriorOption g k) (J : C.ExteriorOption m k) :
    mass (fun c => Cut.same c g = false ∧ Cut.same c m = false ∧ Cut.same c k = true) = 1/8 := by
  obtain ⟨a,_,_,ht⟩ := H.triangle
  obtain ⟨b,_,_,hu⟩ := J.triangle
  have hn : ({g,a,k} : Finset _) ≠ {m,b,k} := by
    intro he
    have hm : g ∈ ({m,b,k} : Finset _) := by rw [← he]; simp
    rw [mem_insert,mem_insert,mem_singleton] at hm
    have hk : C.Tag k k := .inl ⟨H.1,rfl⟩
    rcases hm with hm|rfl|rfl
    · exact D.gm hm
    · exact C.tagged_partner_out h.feasible D.single D.last hu hk D.second
    exact C.tag_out h.feasible hk (IsFeasible.single_sub (C.single_ordinary D.single) D.second)
  have he : (fun c => act g a c ∧ act m b c) =
      fun c => Cut.same c g = false ∧ Cut.same c m = false ∧ Cut.same c k = true := by
    ext c
    rw [act_iff_red ht,act_iff_red hu]
    tauto
  rw [← he]
  exact Tuza.Requests.together ht hu hn

theorem three_active (H : C.ExteriorOption g k) (J : C.ExteriorOption m k)
    (K : C.ExteriorOption g l) (hn : k ≠ l) :
    mass (fun c => (Cut.same c g = false ∧ Cut.same c m = false ∧ Cut.same c k = true) ∧
      Cut.same c l = true) = 1/16 := by
  obtain ⟨a,_,_,ht⟩ := H.triangle
  obtain ⟨b,_,_,hu⟩ := J.triangle
  obtain ⟨p,_,_,hv⟩ := K.triangle
  have ht' := (two_and_extra h D.single D.second D.last D.gm ht hu hv
    (.inl ⟨H.1,rfl⟩ : C.Tag k k) (.inl ⟨K.1,rfl⟩ : C.Tag l l) hn).2
  rw [← ht']
  congr 1
  ext c
  rw [act_iff_red ht,act_iff_red hv,act_iff_red hu]
  tauto

theorem only_mass (H : C.ExteriorOption g k) (J : C.ExteriorOption m k)
    (K : C.ExteriorOption g l ∨ C.ExteriorOption m l) (hn : k ≠ l) :
    mass (sharedOnly g m {k,l} k) = 1/16 := by
  let E := fun c => Cut.same c g = false ∧ Cut.same c m = false ∧ Cut.same c k = true
  have hh := Tickets.partition E (fun c => Cut.same c l = true)
  have ht : mass (fun c => E c ∧ Cut.same c l = true) = 1/16 := by
    rcases K with K|K
    · exact D.three_active h H J K hn
    rw [← D.swap.three_active h J H K hn]
    congr 1
    ext c
    exact and_congr and_left_comm Iff.rfl
  have he : (fun c => E c ∧ ¬ Cut.same c l = true) = sharedOnly g m {k,l} k := by
    ext c
    simp only [E,sharedOnly,mem_insert,mem_singleton]
    grind only
  rw [he,ht,show mass E = _ from D.simultaneous h H J] at hh
  linarith

theorem one_mass (H : C.ExteriorOption g k) (J : C.ExteriorOption m k) :
    mass (sharedOnly g m {k} k) = 1/8 := by
  simpa [sharedOnly,mass] using D.simultaneous h H J

end Scarce

end
end Tuza.ColorPlan

