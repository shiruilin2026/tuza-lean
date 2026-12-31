import Tuza.ThirdBudget
import Tuza.RequestBill

/-! # The two short purchase rules for a third-demand addition (§17)

The first two contacts use the common red r. The third uses the
first demand e. A substitution on tails saves one payment. When a
spoke needs protection we pay only on its activation, deferring the
other outcomes to the conditional tickets.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit)
open scoped Classical BigOperators
noncomputable section

def shortTail (e a f b p r : Sym2 V) (c : V → Bool) : Finset (Sym2 V) :=
  if act e a c ∧ act e p c ∧ ¬act f b c then {e}
  else (if act e a c ∨ act f b c then {r} else ∅) ∪ (if act e p c then {p} else ∅)

def shortSpoke (e a f b p r : Sym2 V) (c : V → Bool) : Finset (Sym2 V) :=
  if act e a c then
    if act e p c then (if act f b c then {r,e} else {e}) else {r}
  else ∅

def shortCovered (e a f b p r s : Sym2 V) (c : V → Bool) (Z : Finset (Sym2 V)) : Prop :=
  (act e a c → Hits Z {e,a,r}) ∧ (act f b c → Hits Z {f,b,r}) ∧ (act e p c → Hits Z {e,p,s})

omit [Fintype V] in
theorem shortTail_hits (c : V → Bool) : shortCovered e a f b p r s c (shortTail e a f b p r c) := by
  unfold shortTail
  split
  · rename_i h
    exact ⟨fun _ => ⟨e,by simp,by simp⟩,fun ha => (h.2.2 ha).elim,fun _ => ⟨e,by simp,by simp⟩⟩
  exact ⟨fun ha => ⟨r,mem_union_left _ (by simp [ha]),by simp⟩,
    fun hb => ⟨r,mem_union_left _ (by simp [hb]),by simp⟩,
    fun hp => ⟨p,mem_union_right _ (by simp [hp]),by simp⟩⟩

omit [Fintype V] in
theorem shortSpoke_hits (c : V → Bool) (ha : act e a c) :
    shortCovered e a f b p r s c (shortSpoke e a f b p r c) := by
  rw [shortSpoke,ite_eq_left ha]
  split
  · rename_i hp
    split
    · exact ⟨fun _ => ⟨e,by simp,by simp⟩,fun _ => ⟨r,by simp,by simp⟩,fun _ => ⟨e,by simp,by simp⟩⟩
    rename_i hb
    exact ⟨fun _ => ⟨e,by simp,by simp⟩,fun h => (hb h).elim,fun _ => ⟨e,by simp,by simp⟩⟩
  rename_i hp
  exact ⟨fun _ => ⟨r,by simp,by simp⟩,fun _ => ⟨r,by simp,by simp⟩,fun h => (hp h).elim⟩

theorem shortTail_cost (ht : {e,a,r} ∈ triangles G) (hu : {f,b,r} ∈ triangles G)
    (hj : {e,p,s} ∈ triangles G) (hn : ({e,a,r} : Finset _) ≠ {f,b,r})
    (hs : mass (fun c => act e a c ∧ act e p c ∧ ¬act f b c) = 1/16) :
    44 * (𝔼 c, ((shortTail e a f b p r c).card : ℚ)) ≤ 99/4 := by
  have hb : (𝔼 c, ((shortTail e a f b p r c).card : ℚ)) ≤
      mass (fun c => act e a c ∨ act f b c) + mass (act e p) -
        mass (fun c => act e a c ∧ act e p c ∧ ¬act f b c) := by
    unfold mass
    rw [← expect_add_distrib,← expect_sub_distrib]
    apply expect_le_expect
    intro c _
    by_cases ha : act e a c <;> by_cases hf : act f b c <;> by_cases hp : act e p c <;>
      simp [shortTail,ha,hf,hp,bit] <;> norm_num
    all_goals exact_mod_cast (card_le_two : ({r,p} : Finset _).card ≤ 2)
  rw [Tuza.Requests.either ht hu hn,Tuza.Requests.activation hj,hs] at hb
  linarith

theorem shortSpoke_cost (ht : {e,a,r} ∈ triangles G)
    (hs : mass (fun c => act e a c ∧ act e p c ∧ act f b c) = 1/16) :
    116 * (𝔼 c, ((shortSpoke e a f b p r c).card : ℚ)) ≤ 145/4 := by
  have hb : (𝔼 c, ((shortSpoke e a f b p r c).card : ℚ)) ≤
      mass (act e a) + mass (fun c => act e a c ∧ act e p c ∧ act f b c) := by
    unfold mass
    rw [← expect_add_distrib]
    apply expect_le_expect
    intro c _
    by_cases ha : act e a c <;> by_cases hf : act f b c <;> by_cases hp : act e p c <;>
      simp [shortSpoke,ha,hf,hp,bit] ; norm_num
    all_goals exact_mod_cast (card_le_two : ({r,e} : Finset _).card ≤ 2)
  rw [Tuza.Requests.activation ht,hs] at hb
  linarith

include h in
theorem ThirdGrowth.short_cost (A : C.ThirdGrowth S f g m r)
    (H : C.SideBase S f m a d s) (ho : s ∉ extended G F)
    (J : C.SideBase S f g b l t) (ht : {g,p,r} ∈ triangles G)
    (he : e ∈ S) (hne : g ≠ e) (hu : {e,q,r} ∈ triangles G) :
    44 * (𝔼 c, ((shortTail g p e q b r c).card : ℚ)) ≤ 99/4 ∧
    116 * (𝔼 c, ((shortSpoke g p e q b r c).card : ℚ)) ≤ 145/4 := by
  obtain ⟨h₁,h₂⟩ := A.short_saving h H ho J ht he hne hu
  refine ⟨shortTail_cost ht hu J.triangle ?_ h₁,shortSpoke_cost ht h₂⟩
  intro hh
  have hm : g ∈ ({e,q,r} : Finset _) := by rw [← hh]; simp
  rw [mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with hh|rfl|rfl
  · exact hne hh
  · exact C.tagged_partner_out h.feasible A.single he hu
      (.inl ⟨A.basic.1,rfl⟩ : C.Tag r r) A.second
  exact A.basic.1 (mem_union_left _ (IsFeasible.single_sub A.single A.second))

end
end Tuza.ColorPlan
