import Tuza.ScarceTest

/-! # Cost of paying one uncovered mark on tails

The block can save the payment on a balanced split. Otherwise the
random opposite pair alone suffices with probability at least one third.
The per-demand bound sums over actual distinct contact triangles.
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

namespace BlockKit
variable (K : C.BlockKit) (hv : IsFeasible (triangles G) F)
    {c : V → Bool} {σ : C.B → Fin 3}

def missed (g : Sym2 V) (T : Finset (Sym2 V)) (c : V → Bool) (σ : C.B → Fin 3) :=
  Cut.same c g = false ∧ ¬ K.secured false σ c T

theorem missed_active (ha : a ∈ C.blue) (hh : K.missed g {g,a,r} c σ) :
    act g a c :=
  ⟨hh.1,Bool.eq_false_iff.mpr fun hx => hh.2 ⟨a,by simp,.inl ⟨ha,hx⟩⟩⟩

theorem outside_cost (ha : a ∈ C.blue) (ht : {g,a,r} ∈ triangles G) :
    (𝔼 c, 𝔼 σ, bit (K.missed g {g,a,r} c σ)) ≤ 1/4 := by
  rw [← Tuza.Requests.activation ht,mass]
  exact expect_le_expect fun _ _ => expect_le univ_nonempty fun _ _ => Credits.bit_le (K.missed_active ha)

include hv

theorem marked_cost (ha : a ∈ C.blue) (ht : {g,a,r} ∈ triangles G) (hr : r ∈ C.marks) :
    (𝔼 c, 𝔼 σ, bit (K.missed g {g,a,r} c σ)) ≤ 1/8 := by
  obtain ⟨j,hj,hz⟩ := C.inBlock r hr
  let i : C.B := ⟨j,hj⟩
  have hm : r ∈ C.zone i.val := by simpa [i,zone,hj] using hz
  have hrg := triangle_subset_edges G ht (by simp : r ∈ _)
  have hx (c : V → Bool) :
      (𝔼 σ, bit (K.missed g {g,a,r} c σ)) +
        2/3 * bit (act g a c ∧ C.Balanced i.val c) ≤ 2/3 * bit (act g a c) := by
    by_cases hc : act g a c
    case neg =>
      have hn (σ) : ¬ K.missed g {g,a,r} c σ := fun he => hc (K.missed_active ha he)
      simp [hn,hc]
    have hs := Trial.red_same ht hc.1 hc.2
    by_cases hb : C.Balanced i.val c
    · have hn (σ) : ¬ K.missed g {g,a,r} c σ := fun he =>
        he.2 ⟨r,by simp,.inr (K.paid σ i hm hrg hs (.inr (.inr hb)))⟩
      simp [hn,hc,hb]
    have hu : (𝔼 σ, bit (K.missed g {g,a,r} c σ)) + (𝔼 σ, bit (r ∈ K.buy false σ c)) ≤ 1 := by
      rw [← expect_add_distrib]
      refine expect_le univ_nonempty fun σ _ => ?_
      by_cases hh : r ∈ K.buy false σ c
      · have hn : ¬ K.missed g {g,a,r} c σ := fun he => he.2 ⟨r,by simp,.inr hh⟩
        simp [hn,hh]
      simp [hh,bit]
      split <;> norm_num
    simp only [hb,and_false,Credits.bit_no (not_false),mul_zero,add_zero,Credits.bit_yes hc,mul_one]
    linarith only [hu,K.third false i hm hrg hs]
  have he := expect_le_expect (s := univ) (fun c _ => hx c)
  rw [expect_add_distrib,← mul_expect,← mul_expect] at he
  have hh : (𝔼 c, bit (act g a c)) = 1/4 := Tuza.Requests.activation ht
  have h₁ := mark_chance (by simp [Tests] : C.Tests g ∅) hv ht (i := i) hm (by simp)
  have h₂ : 1/16 ≤ 𝔼 c, bit (act g a c ∧ C.Balanced i.val c) := by
    norm_num [Pass,halfPow] at h₁
    simpa only [act,Simultaneous,and_assoc] using h₁
  linarith only [he,hh,h₂]

theorem full_contact_cost (ht : T ∈ C.fullTriangles g)
    (hn : ∀ k, ¬ C.BasicKey g k) :
    (𝔼 c, 𝔼 σ, bit (K.missed g T c σ)) ≤
      1/8 + (if T ∈ C.exteriorBases g then 1/8 else 0) := by
  obtain ⟨ht,a,ha,r,hr,rfl⟩ := C.mem_fullTriangles.mp ht
  rcases hr with hr|hr
  · have hm := (blue_contact_outer ha hr ht).resolve_left (hn r)
    obtain ⟨b,d,hc,hb⟩ := hm.triangle
    obtain rfl := partner_of_same_red ht hb
    have hu := mem_exteriorBases.mpr ⟨C.mem_baseTriangles.mpr ⟨ht,_,_,_,hc,.inl hr,rfl⟩,
      r,by simp,hr⟩
    rw [ite_eq_left hu]
    linarith only [K.outside_cost ha ht]
  exact (K.marked_cost hv ha ht hr).trans (by split <;> norm_num)

theorem full_cost (g : Sym2 V) (hn : ∀ k, ¬ C.BasicKey g k) :
    44 * (𝔼 c, 𝔼 σ, ((K.payFull g σ c).card : ℚ)) ≤
      11/2 * ((C.fullTriangles g).card + (C.exteriorBases g).card : ℚ) := by
  have ht (c σ) : ((K.payFull g σ c).card : ℚ) ≤
      ∑ T ∈ C.fullTriangles g, bit (K.missed g T c σ) := by
    unfold payFull
    split
    · rename_i hp
      obtain ⟨hc,hu⟩ := hp
      have hw : ∃ T ∈ C.fullTriangles g, ¬ K.secured false σ c T := by
        by_contra! hn
        exact hu ⟨hc,hn⟩
      obtain ⟨T,hT,hq⟩ := hw
      refine le_trans ?_ (single_le_sum (f := fun T => bit (K.missed g T c σ))
        (fun _ _ => Credits.bit_nonneg _) hT)
      rw [Credits.bit_yes (show K.missed g T c σ from ⟨hc,hq⟩)]
      simp
    simpa using (sum_nonneg (s := C.fullTriangles g)
      (f := fun T => bit (K.missed g T c σ)) (fun _ _ => Credits.bit_nonneg _))
  have hp := expect_le_expect (s := univ) fun c _ =>
    expect_le_expect (s := univ) fun σ _ => ht c σ
  simp only [expect_sum_comm] at hp
  have hs := hp.trans (sum_le_sum fun T hT => K.full_contact_cost hv hT hn)
  have he : (C.fullTriangles g).filter (· ∈ C.exteriorBases g) = C.exteriorBases g := by
    ext T
    rw [mem_filter]
    exact and_iff_right_of_imp fun h => base_sub_full hv _ _ (mem_exteriorBases.mp h).1
  rw [sum_add_distrib,sum_const,← sum_filter,he,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hs
  linarith only [hs]

end BlockKit

end
end Tuza.ColorPlan

