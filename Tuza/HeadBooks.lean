import Tuza.HeadGroup

/-! # A simultaneous group for the two-spoke fans and the short spokes -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


open Tuza.Requests
variable (P : X.Plans)

variable (K : C.BlockKit) {D U : Finset (Edges V)} {p : ℝ}

def fanLaw (C : ColorPlan G F) : GroupLaw V := fun S e _ _ => C.AtY S e

def shortLaw (C : ColorPlan G F) : GroupLaw V := fun S e f r =>
  ∃ k m a t j, C.KMember S e k m a t j ∧ ({e,f,r} : Edges V) ∉ C.longObligations e t

include h hi

theorem fan_group (long : Edges V → Sym2 V) (H : ∀ S ∈ D, C.AtY S (long S)) :
    X.HeadGroup K P D (fanLaw C) (169/2 * D.card) := by
  obtain ⟨A,Q,ha,hc⟩ := X.pay_Y h hi P K D long (fun _ => ∅) true H (by simp)
  refine ⟨A,Q,by simpa using ha,?_⟩
  intro b σ c S hs T e k I hn hd
  obtain ⟨he,rfl,⟨U,f,r,J,rfl,_⟩,hq⟩ := hc b σ c S hs T e k I hn hd
  have hY : C.AtY S e := he.symm ▸ H S hs
  refine ⟨rfl,U,f,r,J,rfl,hY,?_,(hY.restrictions h hi J).1,?_⟩
  · intro hu
    obtain ⟨hf,_⟩ := hc true σ c U hu _ f r (partner J h.feasible) hn hd
    have hz : C.AtY U f := hf.symm ▸ H U hu
    exact hY.no_common h J hz.faces
  intro z hz
  subst U
  exact hq z f r J

theorem short_required (J : C.PriorityJoin S T e f r) (H : shortLaw C S e f r) :
    ¬C.Dispensable T {e,f,r} := by
  obtain ⟨k,m,a,t,j,D,hn⟩ := H
  intro hd
  have he : ∀ b ∈ S, b ≠ e → b ≠ k → C.basicTriangles b = ∅ := by
    intro b hb hbe hbk
    rw [D.face,mem_insert,mem_insert,mem_singleton] at hb
    rw [((hb.resolve_left hbe).resolve_left hbk),D.gap]
  have hr := D.toShortSpoke.guard_red (J.common h.feasible) h hi J.outer hd he
  apply hn
  exact mem_union_left _ (mem_obligations.mpr (.inr
    ⟨C.mem_basicTriangles.mpr ⟨J.contact,_,C.single_nonbase h.feasible J.right J.second,
      _,J.outer,rfl⟩,by simp [hr]⟩))

theorem short_group (L : C.KLabels D) :
    X.HeadGroup K P D (shortLaw C) (86 * D.card) := by
  obtain ⟨M⟩ := L.group_exists
  obtain ⟨Y,Q,hb,hc⟩ := L.pool_settles h hi M ∅ K X P
  obtain ⟨π,_,hp⟩ := exists_le_of_expect_le univ_nonempty hb
  refine ⟨Y π,Q π,by simpa [KLabels.budget,mul_comm] using hp,?_⟩
  intro b σ c S hs T e k I hn hd
  obtain ⟨hr,hq⟩ := hc π b σ c S hs T e k I hn hd
  obtain ⟨_,he,hb,⟨m,j,E,_⟩,hnot,U,f,r,J,hT⟩ := id hr
  subst T b e
  have hh : shortLaw C S (L.long S) f r := ⟨_,_,_,_,_,E,hnot⟩
  refine ⟨rfl,U,f,r,J,rfl,hh,?_,short_required h hi J hh,?_⟩
  · intro hu
    have hu' := (hc π true σ c U hu _ f r (partner J h.feasible) hn hd).1
    exact L.no_conflict h M ∅ hr hu' J
  intro z hz
  subst U
  exact hq z f r J rfl

theorem book_group (long : Edges V → Sym2 V) (H : ∀ S ∈ D, C.AtY S (long S)) (L : C.KLabels U) :
    X.HeadGroup K P (D ∪ U) (fun S e f r => fanLaw C S e f r ∨ shortLaw C S e f r)
      (169/2 * D.card + 86 * U.card) := by
  refine X.merge_head h P K (X.fan_group h hi P K long H) (X.short_group h hi P K L) ?_
  rintro S T e f r J (Y : C.AtY S e) ⟨k,m,a,t,j,B,hn⟩
  apply hn
  rw [insert_comm]
  exact (Y.restrictions h hi J).2.2.2 _ _ _ _ B.toShortSpoke

end
end Tuza.ColorPlan.RegularIndex
