import Tuza.ThirdBonus
import Tuza.RegularRisk

/-! # The actual tail discount for the third full contact (§16.1)

Tests are specified by their blue partners. The remaining contact can
have a single partner, so the balanced-block argument is applied without
a book hypothesis on that contact.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open Tuza.Credits (bit halfPow)
open scoped BigOperators Classical
noncomputable section
namespace BlockKit
variable (K : C.BlockKit) {A : Finset (Sym2 V)} {i : C.B}

def skipFull (e : Sym2 V) (σ : C.B → Fin 3) (c : V → Bool) :=
  Cut.same c e = false ∧ ∀ T ∈ C.fullTriangles e, K.secured false σ c T

def payFull (e : Sym2 V) (σ : C.B → Fin 3) (c : V → Bool) :=
  if Cut.same c e = false ∧ ¬ K.skipFull e σ c then ({e} : Finset _) else ∅

def fullChance (e : Sym2 V) := 𝔼 c : V → Bool, 𝔼 σ, bit (K.skipFull e σ c)

theorem payFull_hits (I : C.Incidence S T e k) (σ : C.B → Fin 3) (c : V → Bool)
    (hn : ¬ K.secured false σ c T) : ¬ Disjoint T (K.payFull e σ c) := by
  have he : Cut.same c e = false :=
    Bool.eq_false_iff.mpr (fun h => hn ⟨_,I.demand_mem,.inl ⟨I.2.2.2.1,h⟩⟩)
  have hs : ¬ K.skipFull e σ c := by
    intro hh
    obtain ⟨ht,_,_,_,p,hp,r,hr,_,he⟩ := I
    exact hn (hh.2 _ (C.mem_fullTriangles.mpr ⟨ht,p,hp,r,hr,he⟩))
  exact not_disjoint_iff.mpr ⟨_,I.demand_mem,by simp [payFull,he,hs]⟩

theorem payFull_mean (he : e ∈ G.edgeSet) :
    (𝔼 c, 𝔼 σ, ((K.payFull e σ c).card : ℚ)) + K.fullChance e = 1/2 := by
  rw [fullChance,← expect_add_distrib,← Cut.edge_half he false]
  apply expect_congr rfl
  intro c _
  rw [← expect_add_distrib,← Fintype.expect_const (ι := C.B → Fin 3) (if Cut.same c e = false then (1 : ℚ) else 0)]
  apply expect_congr rfl
  intro σ _
  by_cases hs : K.skipFull e σ c
  · simp [payFull,hs,hs.1]
  by_cases hc : Cut.same c e = false <;> simp [payFull,hs,hc]

variable (hf : IsFeasible (triangles G) F)
include hf

theorem pointFull (ht : {e,f,r} ∈ triangles G) (hb : f ∈ C.blue) (hr : r ∈ C.zone i.val)
    (other : ∀ T ∈ C.fullTriangles e, T = {e,f,r} ∨ ∃ p ∈ A, p ∈ T)
    (D : C.Tests e A) (c : V → Bool) :
    1/3 * bit (Pass e A c) + 2/3 * bit (Pass e (insert f A) c) +
        2/3 * bit (Pass e A c ∧ Cut.same c f = false ∧ C.Balanced i.val c) ≤
      𝔼 σ, bit (K.skipFull e σ c) := by
  rw [Pass.insert_iff]
  have win (σ) (hp : Pass e A c) (hw : Cut.same c f = true ∨ r ∈ K.buy false σ c) :
      K.skipFull e σ c := by
    refine ⟨hp.1,?_⟩
    intro T hT
    rcases other T hT with rfl|⟨p,hp',hpt⟩
    · rcases hw with hw|hw
      · exact ⟨f,by simp,.inl ⟨hb,hw⟩⟩
      exact ⟨r,by simp,.inr hw⟩
    exact ⟨p,hpt,.inl ⟨(D _ hp').blue,hp.2 _ hp'⟩⟩
  by_cases hp : Pass e A c
  case neg =>
    simp only [hp,false_and,Credits.bit_no (not_false),mul_zero,add_zero]
    exact le_expect univ_nonempty fun _ _ => Credits.bit_nonneg _
  have hrg := C.zone_edge hf (mem_filter.mp (C.sub i.property)).1 hr
  cases hv : Cut.same c f with
  | true =>
    apply le_expect univ_nonempty
    intro σ _
    rw [Credits.bit_yes (win σ hp (.inl hv))]
    norm_num [hp,bit]
  | false =>
    have hx := Trial.red_same ht hp.1 hv
    by_cases hB : C.Balanced i.val c
    · apply le_expect univ_nonempty
      intro σ _
      rw [Credits.bit_yes (win σ hp (.inr (K.paid σ i hr hrg hx (.inr (.inr hB)))))]
      norm_num [hp,hB,bit]
    have hh := K.third false i hr hrg hx
    refine le_trans ?_ (hh.trans (expect_le_expect fun σ _ =>
      Credits.bit_le fun hm => win σ hp (.inr hm)))
    norm_num [hp,hB,bit]

theorem discount (D : C.Tests e A) (he : e ∈ G.edgeSet) (ha : A.card ≤ 2)
    (ht : {e,f,r} ∈ triangles G) (hb : f ∈ C.blue) (hr : r ∈ C.marks) (hn : f ∉ A)
    (other : ∀ T ∈ C.fullTriangles e, T = {e,f,r} ∨ ∃ p ∈ A, p ∈ T) :
    3/32 ≤ K.fullChance e := by
  obtain ⟨b,hi,hz⟩ := C.inBlock _ hr
  let i : C.B := ⟨b,hi⟩
  have hm : r ∈ C.zone i.val := by simpa [i,zone,hi] using hz
  have h₁ := D.chance hf he
  have h₂ := Pass.insert_chance D (show C.Trial e f from ⟨hb,_,.inr hr,ht⟩) hf he
  have h₃ := mark_chance D hf ht (i := i) hm hn
  have hu := expect_le_expect (s := univ)
    (fun c _ => K.pointFull hf ht hb hm other D c)
  rw [expect_add_distrib,expect_add_distrib,← mul_expect,← mul_expect,← mul_expect] at hu
  rw [Credits.halfPow_succ (A.card + 1)] at h₂
  rw [Credits.halfPow_succ (A.card + 3),Credits.halfPow_succ (A.card + 2),
    Credits.halfPow_succ (A.card + 1)] at h₃
  have h₀ : 1/8 ≤ halfPow (A.card + 1) :=
    le_trans (by decide +kernel : (1/8 : ℚ) ≤ halfPow 3) (Credits.halfPow_anti (by omega))
  exact le_trans (by linarith only [h₀,h₁,h₂,h₃]) hu

end BlockKit
end
end Tuza.ColorPlan
