import Tuza.ShortPriority

/-! # A long exterior base and at most one simultaneous priority split (§15) -/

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


def baseNeed (f b e a q : Sym2 V) : Event V := fun c =>
  act f b c ∧ ¬ (act e a c ∧ ¬act e q c)

def baseWithSlot (f b e a q k : Sym2 V) (permit : Prop) (c : V → Bool) : Finset (Sym2 V) :=
  if baseNeed f b e a q c ∨ (¬permit ∧ act f k c) then {f} else ∅

omit [Fintype V] in
theorem baseWithSlot_hits (c : V → Bool) (permit : Prop) (ha : act f b c) :
    ¬ Disjoint {f,b,r} (oneShort e a r e q c ∪ baseWithSlot f b e a q k permit c) := by
  by_cases hh : act e a c ∧ ¬act e q c
  · exact not_disjoint_iff.mpr ⟨r,by simp,mem_union_left _ (by simp [oneShort,hh.1,hh.2])⟩
  exact not_disjoint_iff.mpr ⟨f,by simp,mem_union_right _
    (by simp [baseWithSlot,baseNeed,ha,hh])⟩

theorem baseWithSlot_bound (hf : IsFeasible (triangles G) F)
    (D : C.Trial f b) (H : C.Trial f k)
    (hu : mass (baseNeed f b e a q) ≤ 3/16) (permit : Prop) :
    (𝔼 c, ((baseWithSlot f b e a q k permit c).card : ℚ)) ≤
      3/8 - (3/16)*bit permit := by
  let L : Event V := fun c => baseNeed f b e a q c ∨ (¬permit ∧ act f k c)
  have he : (𝔼 c, ((baseWithSlot f b e a q k permit c).card : ℚ)) = mass L := by
    apply expect_congr rfl
    intro c _
    unfold baseWithSlot
    change ((if L c then ({f} : Finset _) else ∅).card : ℚ) = bit (L c)
    by_cases hh : L c <;> simp [hh]
  rw [he]
  by_cases hp : permit
  · norm_num [L,hp]
    linarith
  have h₁ := Tickets.partition L (act f b)
  have h₂ : mass (fun c => L c ∧ ¬act f b c) ≤ mass (fun c => act f k c ∧ ¬act f b c) := by
    refine mass_le fun c h => ⟨?_,h.2⟩
    exact (h.1.resolve_left (fun hu => h.2 hu.1)).2
  have h₃ : mass (fun c => L c ∧ act f b c) ≤ mass (act f b) := mass_le fun _ h => h.2
  obtain ⟨_,_,ht⟩ := D.contact
  rw [Tuza.Requests.activation ht] at h₃
  rw [Credits.bit_no hp]
  linarith only [h₁,h₂,h₃,extra_act hf D H]

namespace Giant
variable (A : C.Giant S f e m a r i)
    (U : C.SideBase S f p q d l) (hl : l ∉ extended G F)
    (X : C.RegularIndex) (P : X.Plans)
include A h U hl

theorem base_need (B : C.Calls b n) (ht : {f,b,r} ∈ triangles G) :
    p = e ∧ mass (baseNeed f b e a q) = 3/16 := by
  have H : C.ExteriorOption f r := ⟨A.outer,b,n,r,B,A.tag,.inl A.outer,ht⟩
  have hn := A.long_ne h U hl H
  have he : p = e := by
    have hh := U.edge
    rw [A.face,mem_insert,mem_insert,mem_singleton] at hh
    rcases hh.resolve_left U.other with he|rfl
    · exact he
    exact False.elim (hn (A.shares _ (U.exterior hl).2))
  subst p
  have h₁ := (two_and_extra h A.single A.second A.first (A.distinct h.feasible).1.symm
    A.triangle ht U.triangle A.tag (.inl ⟨hl,rfl⟩) hn.symm).2
  have h₂ := Tuza.Requests.together A.triangle ht (by
    intro he
    have hm : f ∈ ({e,a,r} : Finset _) := by rw [he]; simp
    rw [mem_insert,mem_insert,mem_singleton] at hm
    exact A.outer (mem_union_left _ (((hm.resolve_left (A.distinct h.feasible).1).resolve_left
      ((A.side h.feasible).miss h.feasible A.single A.first)) ▸ IsFeasible.single_sub A.single A.first)))
  have h₃ := Tickets.partition (fun c => act e a c ∧ act f b c) (act e q)
  have h₄ := Tickets.partition (act f b) (fun c => act e a c ∧ ¬act e q c)
  rw [show (fun c => (act e a c ∧ act f b c) ∧ act e q c) =
    (fun c => act e a c ∧ act e q c ∧ act f b c) by ext; tauto,h₁,h₂] at h₃
  rw [show (fun c => act f b c ∧ act e a c ∧ ¬act e q c) =
    (fun c => (act e a c ∧ act f b c) ∧ ¬act e q c) by ext; tauto,
    Tuza.Requests.activation ht] at h₄
  refine ⟨rfl,?_⟩
  unfold baseNeed
  linarith only [h₃,h₄]

include hinj
theorem base_price {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (B : C.Calls b n) (ht : {f,b,r} ∈ triangles G) (H : C.Trial f k)
    (permit : Ω → Prop) (paid : Bool)
    (hp : (if paid then 1 else 1/2 : ℚ) ≤ 𝔼 ω, bit (permit ω))
    {ticket : ℚ} (hc : ticket ≤ 15/2) :
    22 + 116 * (𝔼 c, ((oneShort e a r p q c).card : ℚ)) + ticket +
      72 * (𝔼 ω, 𝔼 c, ((baseWithSlot f b e a q k (permit ω) c).card : ℚ)) +
      5 * ((if paid then 1 else 0) + (X.enabledUnshared P S f r l).card : ℚ) + 1 ≤ 86 := by
  have hn : (C.exteriorBases f).Nonempty :=
    ⟨_,mem_exteriorBases.mpr ⟨C.mem_baseTriangles.mpr ⟨ht,b,n,r,B,.inl A.outer,rfl⟩,
      r,by simp,A.outer⟩⟩
  have hu := (A.base_need h U hl B ht).2
  have H₁ := expect_le_expect (s := univ) fun ω _ => baseWithSlot_bound h.feasible
    (show C.Trial f b from ⟨B.blue h.feasible,r,.inl A.outer,ht⟩) H hu.le (permit ω)
  rw [expect_sub_distrib,Fintype.expect_const,← mul_expect] at H₁
  have H₂ := A.unshared_base_price h hinj U hl X P hn paid le_rfl
  cases paid <;> norm_num at hp H₂ ⊢ <;> linarith only [H₁,H₂,A.oneShort_mean p q,hc,hp]

end Giant
end
end Tuza.ColorPlan
