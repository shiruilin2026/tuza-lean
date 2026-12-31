import Tuza.Direct16Prices
import Tuza.Direct20WirePrice
/-! ## §16. The permission test against K, Y and the scarce sites -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g k r p q d t : Sym2 V} {u v x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
open Tuza.Requests
open Draft14 (Coin)
variable {X : C.RegularIndex} {i : Fin (singleCount F)}
    (A : X.MultipleRow i) (K : C.BlockKit) (P : X.Plans)

namespace MultipleRow

open Draft14 Draft14.Direct20

open Credits.Priority
variable (D : Direct20.Policy X) {w : JointDraw V} {a : C.scarceSites}
    (J : C.PriorityJoin (X.entry i) S f g r)
include h hi

theorem receive_refers16 (ht : T ∈ A.receive16) : ¬ D.refers P w i T := by
  rintro ⟨U,hU,g,f,r,H,rfl,hm⟩
  rw [insert_comm] at ht
  have R := A.intake16 h hi H.flip ht
  rcases hm with ⟨hy,he,_⟩|⟨a,rfl,rfl,_,hn⟩|⟨hk,hl⟩
  · exact (R.protectedAt h hi H.flip).noFans (he.symm ▸ D.fan _ hy)
  · rcases R.scarce h hi H.flip (D.Y.face a) (D.Y.row a) with he|he
    · rw [Direct20.Policy.duty,ScarceTable.obligation,he,ScarceRate.demand] at hn
      exact hn trivial
    rw [Direct20.Policy.duty,ScarceTable.obligation,he,ScarceRate.demand] at hn
    exact hn (.inl (by rw [insert_comm]; exact R.indispensable h hi H.flip))
  obtain ⟨_,rfl,_,⟨m,j,B,hb⟩,ho,_⟩ := hl
  exact R.no_K h hi H.flip ⟨_,_,_,_,_,B,ho⟩

include J

theorem paired_refers16 (ht : {f,g,r} ∈ A.ask16) (hp : A.paired16 {f,g,r})
    (hl : i ∈ late X) (hk : S ∉ X.shortMembers) (hm : D.refers P w i {f,g,r}) :
    ¬key w.1 f < key w.1 g := by
  rw [insert_comm] at hm
  rcases (D.same h J.flip hm).2 with ⟨hy,he,_⟩|⟨a,he,hg,_,hn⟩|⟨hk',_⟩
  · have hq := A.fan16 h hi J ht (he.symm ▸ D.fan _ hy)
    exact (A.not_paired16 (by rw [hq]; norm_num) hp).elim
  · subst S g
    have hd : D.Y.rate a ≠ .direct := by
      intro he
      rw [Direct20.Policy.duty,ScarceTable.obligation,he,ScarceRate.demand] at hn
      exact hn trivial
    have hs : D.Y.rate a ≠ .split := by
      intro he
      rw [Direct20.Policy.duty,ScarceTable.obligation,he,ScarceRate.demand] at hn
      have hdisp : C.Dispensable a.val {D.Y.first a,f,r} :=
        by_contra fun h₀ => hn (.inl h₀)
      rw [insert_comm] at hdisp
      have hq := A.guard16 h hi J ht hdisp
      exact A.not_paired16 (by linarith only [hq]) hp
    obtain ⟨hb,hb'⟩ := A.scarce16 h hi J (D.Y.face a) (D.Y.row a) ht hp hd hs
    exact D.B_order h hb J.flip hb' (late_outside X hl)
      (fun hu => (mem_filter.mp (late_out X hl)).2 (mem_union_right _ (mem_union_right _ hu))) hm
  exact (hk hk').elim

theorem urgent16 (he : S = a.val) (hr : D.Y.rate a = .C3 ∨ D.Y.rate a = .C4)
    (ht : {f,g,r} ∈ A.ask16 ∨ {f,g,r} ∈ A.receive16) :
    {f,g,r} ∈ A.ask16 ∧ ¬A.paired16 {f,g,r} := by
  subst S
  have hg : g = D.Y.first a := by_contra fun hh =>
    (D.Y.face a).blank _ J.second hh _ (J.flip.basic h.feasible)
  subst g
  rcases ht with ht|ht
  · have hq := A.expensive16 h hi J (D.Y.face a) (D.Y.row a) ht hr
    exact ⟨ht,A.not_paired16 (by rw [hq]; norm_num)⟩
  have hs := (A.intake16 h hi J ht).scarce h hi J (D.Y.face a) (D.Y.row a)
  rcases hs with hs|hs <;> simp [hs] at hr


end MultipleRow
end RegularIndex

end
end Tuza.ColorPlan
