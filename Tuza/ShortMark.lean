import Tuza.ShortStars

/-! # A single extra marked payment at K (§15)
The same purchase rule allows an arbitrary suppression event. Without
suppression the balanced outcomes improve the price to 11/2. With
the short activation suppressed the simple one-third bound suffices.
-/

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


theorem extra_act (hf : IsFeasible (triangles G) F)
    (D : C.Trial e a) (J : C.Trial e b) :
    mass (fun c => act e b c ∧ ¬ act e a c) ≤ 1/8 := by
  obtain ⟨r,_,ht⟩ := D.contact
  have hh : C.Tests e {a,b} := by
    intro k hk
    rw [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact D
    exact J
  have hh' := (longTake_bound hf (triangle_subset_edges G ht (by simp : e ∈ _)) hh).trans
    (sub_le_sub_left (Credits.halfPow_anti (Nat.succ_le_succ card_le_two)) (1/2))
  have hi := Tickets.partition (longTake e {a,b}) (act e a)
  have he : longTake e {a,b} = fun c => act e a c ∨ act e b c := by
    ext c
    simp [longTake,act]
  rw [he,show (fun c => (act e a c ∨ act e b c) ∧ act e a c) = act e a by ext c; tauto,
    show (fun c => (act e a c ∨ act e b c) ∧ ¬ act e a c) =
      (fun c => act e b c ∧ ¬act e a c) by ext c; tauto,Tuza.Requests.activation ht,← he] at hi
  norm_num [halfPow] at hh'
  linarith only [hi,hh']

namespace BlockKit
variable (K : C.BlockKit) (hf : IsFeasible (triangles G) F)

def payMark (e b s : Sym2 V) (P : Event V) (σ : C.B → Fin 3) (c : V → Bool) :=
  if P c ∧ act e b c ∧ s ∉ K.buy false σ c then ({e} : Finset _) else ∅

theorem mark_hits {P : Event V} {σ : C.B → Fin 3} {c : V → Bool} (hp : P c) (hc : act e b c) :
    s ∈ K.buy false σ c ∨ e ∈ K.payMark e b s P σ c :=
  or_iff_not_imp_left.mpr fun hn => by simp [payMark,hp,hc,hn]

theorem mark_bound {i : C.B} (ht : {e,b,s} ∈ triangles G) (hm : s ∈ C.zone i.val)
    (P : Event V) :
    (𝔼 c, 𝔼 σ, ((K.payMark e b s P σ c).card : ℚ)) +
        2/3 * mass (fun c => (P c ∧ act e b c) ∧ C.Balanced i.val c) ≤
      2/3 * mass (fun c => P c ∧ act e b c) := by
  rw [mass,mass,mul_expect,mul_expect,← expect_add_distrib]
  apply expect_le_expect
  intro c _
  by_cases ha : P c ∧ act e b c
  case neg =>
    have hn (σ : C.B → Fin 3) : K.payMark e b s P σ c = ∅ := by
      rw [payMark,ite_eq_right (fun h => ha ⟨h.1,h.2.1⟩)]
    simp [hn,ha]
  have he := triangle_subset_edges G ht (by simp : s ∈ _)
  have hs := Tuza.Requests.red_same ht c ha.2
  by_cases hb : C.Balanced i.val c
  · have hbuy (σ) := K.paid (coin := false) σ i hm he hs (.inr (.inr hb))
    simp [payMark,hbuy,ha,hb]
  have hd := K.third false i hm he hs
  have hall : (𝔼 σ, ((K.payMark e b s P σ c).card : ℚ)) +
      (𝔼 σ, bit (s ∈ K.buy false σ c)) = 1 := by
    rw [← expect_add_distrib,← Fintype.expect_const (ι := C.B → Fin 3) (1 : ℚ)]
    apply expect_congr rfl
    intro σ _
    by_cases hh : s ∈ K.buy false σ c <;> simp [hh,payMark,ha.1,ha.2,bit]
  simp only [ha,hb, true_and, Credits.bit_yes trivial, Credits.bit_no not_false]
  linarith

include hf
theorem grouped_mark (ht : {e,b,s} ∈ triangles G) (hm : s ∈ C.marks) :
    44 * (𝔼 c, 𝔼 σ, ((K.payMark e b s (fun _ => True) σ c).card : ℚ)) ≤ 11/2 := by
  obtain ⟨j,hj,hz⟩ := C.inBlock _ hm
  let i : C.B := ⟨j,hj⟩
  have hz' : s ∈ C.zone i.val := by simpa [zone,i,hj] using hz
  have hd := K.mark_bound ht hz' (fun _ => True)
  have hc := mark_chance (e := e) (i := i) (A := ∅) (by simp [Tests]) hf ht hz' (by simp)
  have hc' : 1/16 ≤ mass (fun c => act e b c ∧ C.Balanced i.val c) := by
    norm_num [Pass,halfPow,mass,act,Simultaneous,and_assoc] at hc ⊢
    exact hc
  simp only [true_and,Tuza.Requests.activation ht] at hd
  linarith only [hc',hd]

theorem solo_mark (D : C.Trial e a) (J : C.SideBase S f e b l s) (hm : s ∈ C.marks) :
    44 * (𝔼 c, 𝔼 σ, ((K.payMark e b s (fun c => ¬act e a c) σ c).card : ℚ)) ≤ 11/3 := by
  obtain ⟨j,hj,hz⟩ := C.inBlock _ hm
  let i : C.B := ⟨j,hj⟩
  have hz' : s ∈ C.zone i.val := by simpa [zone,i,hj] using hz
  have hd := K.mark_bound J.triangle hz' (fun c => ¬act e a c)
  have hc := extra_act hf D (show C.Trial e b from ⟨J.call.blue hf,_,J.red,J.triangle⟩)
  rw [show (fun c => act e b c ∧ ¬act e a c) =
    fun c => ¬act e a c ∧ act e b c by ext c; tauto] at hc
  linarith only [hc,hd,mass_nonneg (fun c => (¬act e a c ∧ act e b c) ∧ C.Balanced i.val c)]

end BlockKit
end
end Tuza.ColorPlan
