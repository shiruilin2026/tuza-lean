import Tuza.MultiplePooledHigh

/-! # Separate base payments on the short demand and a pooled short designation (§16) -/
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


namespace BlockKit
variable (K : C.BlockKit)

include h in
theorem two_base_tail (hs : {S} ∈ F) (he : e ∈ S) (hn : (C.baseTriangles e).card = 2) :
    K.TailBudget S (fun f _ T => f = e ∧ T ∈ C.baseTriangles e) (33/2) := by
  obtain ⟨T,R,_,hh⟩ := card_eq_two.mp hn
  have ht : T ∈ C.baseTriangles e := by rw [hh]; simp
  have hr : R ∈ C.baseTriangles e := by rw [hh]; simp
  obtain ⟨ht,a,d,r,H,hr',rfl⟩ := C.mem_baseTriangles.mp ht
  obtain ⟨hu,b,l,s,J,hs',rfl⟩ := C.mem_baseTriangles.mp hr
  have ha := H.blue h.feasible
  have hb := J.blue h.feasible
  have hed := h.feasible.occupied_edges (IsFeasible.single_sub hs he)
  have hz := double_rate h.feasible hed (C := C)
    (show C.Trial e a from ⟨ha,_,hr',ht⟩)
    (show C.Trial e b from ⟨hb,_,hs',hu⟩)
  let M := fun c => act e a c ∨ act e b c
  refine ⟨fun c _ => if M c then {e} else ∅,?_,?_⟩
  · intro c σ T f k I hd hn
    obtain ⟨hf,hm⟩ := hd
    subst f
    rw [hh,mem_insert,mem_singleton] at hm
    have hblue := C.single_edge_blue h.feasible hs he
    have hact : M c := by
      rcases hm with rfl|rfl
      · exact .inl (BlockKit.unpaid_act hn hblue ha)
      exact .inr (BlockKit.unpaid_act hn hblue hb)
    exact not_disjoint_iff.mpr ⟨e,I.demand_mem,by simp [hact]⟩
  have heq (c) : ((if M c then ({e} : Edges V) else ∅).card : ℚ) = bit (M c) :=
    by by_cases h : M c <;> simp [h]
  simp only [heq,Fintype.expect_const]
  change 44 * mass M ≤ _
  unfold M
  linarith only [hz]

end BlockKit

namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}

open MultipleLengths
variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅) (hx : 1 ≤ (C.exteriorBases s(v,x)).card)

include he A h hinj hx
theorem pooled_short (hs : C.OnlySingles (tri u v x) s(u,x)) :
    X.PartialBill K P D L i (fun _ U => U ∈ C.basicTriangles s(u,x)) 18 := by
  obtain ⟨T,ht⟩ := card_eq_one.mp A.short
  have hm : T ∈ C.basicTriangles s(u,x) := by rw [ht]; simp
  simp only [ht,mem_singleton]
  exact X.both_single h hinj K P D L hm (by rw [he]; exact (A.arms h).2.1)
    (by rw [he]; exact hs _ hm) (X.multiple_short h hinj he A hx _ hm)

include hg
theorem pooled_variable {q P' : ℚ} (hb : (C.baseTriangles s(u,x)).card = 2)
    (H : C.OnlySingles (tri u v x) s(u,x) →
      X.PartialBill K P D L i (fun _ U => U ∈ C.basicTriangles s(u,x)) (↑q : ℝ))
    (hp : 72 * rate (2 + (C.exteriorBases s(v,x)).card) + 77/2 +
      (C.exteriorBases s(u,x)).card * (27/4) + q ≤ P') :
    X.MarkPageBill K P D L i (↑P' : ℝ) := by
  obtain ⟨hf,he',_⟩ := A.arms h
  have hs : C.OnlySingles (tri u v x) s(u,x) := by
    refine (A.short_kind h).resolve_right ?_
    rintro ⟨p,r,H,hp⟩
    rw [←card_exteriorOptions A.single hf,A.spoke_no_outer h hinj H hp,card_empty] at hx
    omega
  have ht := all_lights A.single he' (hs.free h.feasible A.single he')
  rw [card_exteriorOptions A.single he',←he] at ht
  obtain ⟨R,_,hr,hfee,hd⟩ := TicketSite.light_receipt h.feasible (X.entry_single i) ht.1
  obtain ⟨Y,hY,hq⟩ := (K.one_demand (h.feasible.occupied_edges (IsFeasible.single_sub A.single hf))).union
    (K.two_base_tail h A.single he' hb)
  have hv : C.basicTriangles s(v,x) ∪ C.exteriorBases s(v,x) ⊆ C.fullTriangles s(v,x) :=
    union_subset (C.basic_sub_full _) (fun _ ht => base_sub_full h.feasible C _ (mem_exteriorBases.mp ht).1)
  obtain ⟨Z,_,hc,hZ⟩ := duo_purchase h.feasible A.single hf hv
  have hcost := hc.trans (mul_le_mul_of_nonneg_left
    (duo_rate (card_union_le _ _)) (by norm_num))
  rw [A.two] at hcost
  refine X.finish_bill K P D L R hr.safe (fun b σ c => if b then Z c else Y c σ)
    (H hs) ?_ ?_
  · intro b σ c T e k I hn hu hdis
    have hh := I
    rw [he] at hh
    by_cases hshort : T ∈ C.basicTriangles s(u,x)
    · exact .inr hshort
    cases b
    · exact (hY c σ T e k hh (by
        rcases where_paid hg hh with he|he
        · exact .inr ⟨he,(A.short_list (he ▸ I.full)).resolve_left hshort⟩
        exact .inl he) hu hdis).elim
    have hj := (I.at_outer h.feasible hu).1
    rcases where_paid hg hh with rfl|rfl
    · exact .inl (hd K σ c _ (I.option (hj.resolve_left fun hk => hshort (I.basic hk))) hu)
    exact (hZ K σ c T (mem_union.mpr (hj.imp I.basic I.option)) hu hdis).elim
  have hfee' : R.fee ≤ (C.exteriorBases s(u,x)).card * (27/4) := by
    rw [hfee]
  simp only [markBill,Bool.false_eq_true,↓reduceIte,Fintype.expect_const]
  have hh : 72 * (𝔼 c, ((Z c).card : ℚ)) + 44 * (𝔼 c, 𝔼 σ, ((Y c σ).card : ℚ)) +
      R.fee + q ≤ P' := by linarith only [hq,hfee',hp,hcost]
  have hh' := (Rat.cast_le (K := ℝ)).mpr hh
  push_cast at hh' ⊢
  exact hh'

theorem pooled_low {P' : ℚ} (hb : (C.baseTriangles s(u,x)).card = 2)
    (hp : 72 * rate (2 + (C.exteriorBases s(v,x)).card) + 70 ≤ P') :
    X.MarkPageBill K P D L i (↑P' : ℝ) := by
  refine X.pooled_variable h hinj K P D L he A hg hx hb (q := 18)
    (fun hs => by simpa using X.pooled_short h hinj K P D L he A hx hs) ?_
  have hext : ((C.exteriorBases s(u,x)).card : ℚ) ≤ 2 := by
    exact_mod_cast (A.counts h hinj).2.trans hb.le
  linarith only [hp,hext]

end RegularIndex
end
end Tuza.ColorPlan
