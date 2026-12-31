import Tuza.Direct15Priority
import Tuza.Direct22Deal
import Tuza.Direct20WireExclusions

/-! # §15. Compatibility at the actual long contacts of U and U₂ -/
namespace Tuza.ColorPlan.RegularIndex.Direct22
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 (Coin)
open MultipleRow (Head16 chance16 trigger16 billed16 heads16 total16 price16 triggered16)
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T R W : Edges V}
    {f g m a p e l r : Sym2 V} {X : C.RegularIndex}
    {i : Fin (singleCount F)} {K : C.BlockKit}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {U : C.MarkBuy}


open Draft14 Draft14.Direct20 Draft19
namespace Groups
open Credits.Priority (key)
open Tuza.Requests (Offer)
variable {o o' : Offer} {t d k u l' n : Sym2 V}
    {i' : Fin (singleCount F)} {w : JointDraw V} {s : Coin V}
    {E : Finset (Fin (singleCount F))} {N : Edges V → Tuza.Requests.Neighbor}
    {W₀ : Wire X} {long : Fin (singleCount F) → Edges V → Prop}
    {v₀ : JointDraw V → Supply F}

open Direct15

section Geometry
variable (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (J : C.PriorityJoin (X.entry i) (X.entry i') f g r)
include h J

theorem no_rigid15 (ha : X.AddedReceiver i f r) : ¬C.DuoRigid (X.entry i) f r := by
  intro H
  obtain ⟨k,a,s,u,D,B,hb⟩ := ha
  have hs := H _ _ _ D.side_contact D.outer (.inl D.ordinary)
  rcases B with B|B|⟨⟨_,B⟩,hn⟩
  · exact hb B.1
  · obtain ⟨u,v,w,x,y,_,ht,_,hg,hr,hn⟩ := J.flip.shape h.feasible
    rw [ht,hg,hs,hr] at B
    simp at hn
    obtain ⟨_,_,_,he⟩ := B _ (tip_edge u w y) (by rw [ne_eq,Sym2.eq_iff]; grind only)
    obtain ⟨c,hc,hd⟩ := common_vertex_in_triangle he (by simp : s(u,y) ∈ _)
      (by simp : s(v,w) ∈ _)
    simp only [Sym2.mem_iff] at hc hd
    grind only
  apply hn hs
  intro p q d l A
  exact A.red.resolve_left fun hl => (J.flip.issued_option h B hs A hl).1
    (H _ _ _ A.contact hl (.inr ⟨_,A.call⟩))

theorem priority15 (he : T = {f,g,r}) {u : Bool}
    (hu : u = true → X.AddedReceiver i' g r ∨ Shared X i f r) :
    priority X i T f (wins f g) u := by
  intro j _ p t J' ht w s hg
  have eq : ({g,f,r} : Edges V) = {p,f,t} := by
    rw [insert_comm,←he,ht,insert_comm]
  obtain ⟨hj,rfl⟩ := X.join_owner h J.flip J'.flip eq
  obtain rfl := X.entry.injective hj
  have hm : t ∈ ({f,g,r} : Edges V) := by rw [←he,ht];simp
  rw [mem_insert,mem_insert,mem_singleton] at hm
  have hf : t ≠ f := fun hh => J'.outer (hh.symm ▸
    (mem_union_left _ (IsFeasible.single_sub J.left J.first)))
  have hg' : t ≠ g := fun hh => J'.outer (hh.symm ▸
    (mem_union_left _ (IsFeasible.single_sub J.right J.second)))
  obtain rfl := (hm.resolve_left hf).resolve_left hg'
  exact ⟨hg,hu⟩

theorem long_edge15 (he : T = {f,g,r}) (ht : contactLate X i e T) : e = f := by
  obtain ⟨_,_,_,_,J',hh⟩ := ht
  exact X.join_right h J.flip J'.first (by rw [insert_comm,←he,hh];simp)

include hi in
theorem port15 (he : T = {f,g,r}) {A : Port X i T} (hA : A.is15) :
    X.AddedReceiver i f r ∧ ¬C.Dispensable (X.entry i') T ∧
    (X.AddedReceiver i' g r ∨ Shared X i f r → A.legal (wins f g)) ∧
    (A.legal (received (17/2)) ∨ A.legal (wins f g)) := by
  cases A <;> simp only [Port.is15] at hA
  case giant p H ht =>
    obtain rfl := long_edge15 h J he ht
    refine ⟨X.giant_receiver h H _,?_,fun hh => .inr ⟨rfl,priority15 h J he (fun _ => hh)⟩,
      .inl (.inl le_rfl)⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,B,Z,hz,_⟩ := H
    rw [he,insert_comm]
    apply indispensable h hi B J
    intro _ hmark
    obtain ⟨_,hj,hm⟩ := C.inBlock _ (hmark Z)
    exact hz (C.block_subset_extended hj hm)
  case double p ht H =>
    obtain rfl := long_edge15 h J he ht
    have hp := priority15 h J he (u := false) (by simp)
    exact ⟨(H _ _ _ J he).1,(H _ _ _ J he).2,fun _ => ⟨rfl,.inl hp⟩,.inr ⟨rfl,.inl hp⟩⟩

include hi in
theorem special15 {q : ℚ} (he : T = {f,g,r})
    (A : Exceptional C (X.entry i') e t q) (ht : T ∈ Direct17.special C e t) :
    Shared X i f r := by
  obtain ⟨a,m,k,p,d,b,l,H,U,Z,hz,hq⟩ := A.exists_data
  have hh := (mem_filter.mp ht).2.1
  rw [he,mem_insert,mem_insert,mem_singleton] at hh
  have hf : t ≠ f := fun h => hz (h.symm ▸ mem_union_left _ (IsFeasible.single_sub J.left J.first))
  have hg : t ≠ g := fun h => hz (h.symm ▸ mem_union_left _ (IsFeasible.single_sub J.right J.second))
  obtain rfl := (hh.resolve_left hf).resolve_left hg
  obtain ⟨_,_,_,_,_,hT⟩ := C.mem_basicTriangles.mp (mem_filter.mp ht).1
  obtain rfl := X.join_right h J H.first (by rw [←he,hT];simp)
  exact fun _ _ _ _ _ _ _ _ _ A B hB => shared_R h hi H U Z J.flip A B hB

theorem win15 (w : JointDraw V) (s : Coin V) :
    (wins f g).gate w s ∨ (wins g f).gate w s := by
  have hn : f ≠ g := fun he => disjoint_left.mp (J.separate h.feasible) J.first (he.symm ▸ J.second)
  exact lt_or_gt_of_ne (show key w.1 g ≠ key w.1 f from fun he => hn (Credits.Priority.key_injective w.1 he.symm))

end Geometry

theorem deal15 (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {A : Port X i T} {B : Port X i' T} (hl : i ∈ late X) (_hl' : i' ∈ late X)
    (J : C.PriorityJoin (X.entry i) (X.entry i') f g r) (he : T = {f,g,r})
    (hA : A.is15) (hb : B.active) (hB : ¬B.is16) : Deal A B := by
  obtain ⟨ha,hd,hp,hc⟩ := port15 h hi J he hA
  have he' := he.trans (insert_comm _ _ _)
  by_cases h₁ : B.is15
  · obtain ⟨ha',_,hp',_⟩ := port15 h hi J.flip he' h₁
    exact ⟨wins f g,wins g f,hp (.inl ha'),hp' (.inl ha),by simp [wins],win15 h J⟩
  have hw : f ≠ g := fun hfg => disjoint_left.mp (J.separate h.feasible) J.first
    (hfg.symm ▸ J.second)
  have hg : chance16 (wins g f).gate = 1/2 := MultipleRow.compare_price16 hw
  have ho : ¬X.ToRegular i' T := by
    rw [he]
    exact X.no_partner_regular h (partner J h.feasible) (Pair.late_index hl)
      (fun hh => (J.common h.feasible).ne (congrArg X.entry hh))
      (X.incident_meets (J.incidence h.feasible))
  cases B <;> simp only [Port.is15, Port.is16, Port.active,not_true_eq_false] at hb hB h₁
  case spare hs _ => exact (hd hs).elim
  case special p t q H ht =>
    refine ⟨wins f g,wins g f,hp (.inr (special15 h hi J he H ht)),?_,
      by simp [wins],win15 h J⟩
    exact .inl ⟨by simp [ho,wins],hg.le⟩
  case quote o H _ =>
    have hq : 9 ≤ o.price := le_of_not_gt fun hq =>
      no_rigid15 h J ha (H.cheap_protected h hi J.flip he' hq).2.1.rigid
    rcases hc with hpaid|hwin
    · refine ⟨received (17/2),paid (17/2),hpaid,?_,by simp [received,paid],fun _ _ => .inl trivial⟩
      change X.designationFee i' T false + 17/2 + 18 * chance16 (paid (17/2)).gate ≤ _
      have hz : chance16 (paid (V := V) (17/2)).gate = 0 := MultipleRow.noGate16 (by simp [paid])
      rw [hz,designationFee,ite_eq_right ho]
      linarith only [hq]
    refine ⟨wins f g,wins g f,hwin,?_,by simp [wins],win15 h J⟩
    change X.designationFee i' T false + 0 + 18 * chance16 (wins g f).gate ≤ _
    rw [hg,designationFee,ite_eq_right ho]
    linarith only [hq]

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22

