import Tuza.FanGatePack

/-! # The extra point provided by a long-edge witness at a fan (§10.2) -/

namespace Tuza.ColorPlan.FanGate
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {u v x w y p z : V} {i j : PageGroup (Sym2 V)} {f g s t q d : Sym2 V}
  (J : C.FanGate u v x w y) (h : IsOptimal (triangles G) F)
  (R : C.OrdinaryChoice v x p i j)

include J h R

set_option maxHeartbeats 600000 in
theorem exchange (L : C.GuardArm (tri u w y) s(u,w) s(v,w) f g t q d)
    (D : C.Distant (tri u v x) (tri u w y) d)
    (hsep : Disjoint {s(u,v),s(u,w),s(v,w)} ({f,g,t} : Finset _))
    (A : C.BasicTipKey u x z s) (hz : z ≠ y) (hsq : s ≠ q) : False := by
  have hu : s(u,v) ∈ tri u v x := by simp [tri]
  have hv : s(v,x) ∈ tri u v x := by simp [tri]
  have hx := tip_edge u v x
  have hvw : s(v,w) ≠ s := by
    have hs := A.openTip.side
    have hn := J.distinct h.feasible
    simp at hn
    rcases hs with rfl|rfl <;> rw [ne_eq,Sym2.eq_iff] <;> grind only
  have htag : C.Tag s s := .inl ⟨A.2.1,rfl⟩
  obtain ⟨H,ho,hsub,hr,hs,ht,hback⟩ := D.expose h J.tag htag L.tag hvw L.distinct hsq
    (near_left J.triad hu (by simp) (by simp))
    (near_left A.1 hx (by simp [tri]) (by obtain ⟨_,_,heq⟩ := A.openTip.edge; simp [heq]))
    (near_right L.triad L.demand (by simp) (by simp))
  obtain ⟨I,hI,hgI,hdI⟩ := L.source.source hsub
  obtain ⟨hZ,hZ6⟩ := J.deleted hsub
  let Z : GroupFamily (Sym2 V) := {{tri u v x},{tri u w y}}
  let X : Finset (Sym2 V) := {s(v,p),s(x,p)}
  let P : Finset (Finset (Sym2 V)) :=
    {tri v x p,{s(u,v),s(u,w),s(v,w)},{f,g,t}}
  have hP : P.biUnion id = tri v x p ∪
      ({s(u,v),s(u,w),s(v,w)} ∪ ({f,g,t} : Finset _)) := by simp [P]
  have hS : tri u v x ⊆ occupied Z := IsFeasible.single_sub (by simp [Z])
  have hT : tri u w y ⊆ occupied Z := IsFeasible.single_sub (by simp [Z])
  have hIZ : I ∉ Z := (show DeletedSingles Z H from ⟨hZ,by simp [Z]⟩).not_book hI
  have hav := D.choice_avoid R h.feasible ho.feasible hsub hv (C.calls_free h.feasible L.source)
    hback
  have hdx : d ∉ X := fun hm => D.far (near_left R.triangle hv (by simp [tri])
    (by rw [book_sides]; exact mem_insert_of_mem hm))
  have hdp : d ∉ P.biUnion id := by
    rw [hP]
    intro hm
    apply D.far
    rcases mem_union.mp hm with hh|hh
    · exact near_left R.triangle hv (by simp [tri]) hh
    exact (mem_union.mp hh).elim (near_left J.triad hu (by simp))
      (near_right L.triad L.demand (by simp))
  have within : Within Z {u,v,x,w,y} :=
    (Within.one (by simp) (by simp) (by simp)).add (by simp) (by simp) (by simp)
  have hout : z ∉ ({u,v,x,w,y} : Finset V) := by
    have hn := J.witness_out h.feasible R A
    simp at hn ⊢
    grind only
  have hw := A.openTip.ready ho.feasible hsub hZ within hout (hS hx) hs
  have hQ : IsPacking (triangles G) {tri u x z} := (empty_packing _).insert A.1 (by simp)
  obtain ⟨hp,hp3⟩ := J.pack R L h.feasible hsep
  have hlt : score Z + 1 + X.card < 3 * P.card + ({tri u x z} : Finset _).card := by
    have hX : X.card ≤ 2 := card_le_two
    change score Z = 6 at hZ6
    change P.card = 3 at hp3
    rw [card_singleton]
    omega
  refine ho.base_batch_avoidable hZ hI hIZ hdI hdx
    (R.choices (mem_filter.mp hI).1 ho.feasible hsub)
    (fun b hb => hav b (mem_sdiff.mp hb).1) hp hQ ?_ hdp ?_ ?_
    (by simpa using hw.partner) hlt.le (.inr hlt)
  · rw [hP,singleton_biUnion]
    exact (J.witness_disjoint R L h.feasible A hz hsq).symm
  · rw [singleton_biUnion]
    intro hm
    exact D.far (near_left A.1 hx (by simp [tri]) hm)
  · intro e he heo
    rw [hP] at he
    have h₁ := hS hv
    have h₂ := hS hu
    have h₃ := hT (by simp [tri] : s(u,w) ∈ _)
    have h₄ := hT L.demand
    simp only [mem_union,book_sides,mem_insert,mem_singleton] at he
    simp only [X,mem_insert,mem_singleton]
    rcases he with (rfl|rfl|rfl)|(rfl|rfl|rfl)|(rfl|rfl|rfl)
    · exact .inl h₁
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
    · exact .inl h₂
    · exact .inl h₃
    · exact False.elim (hr heo)
    · exact .inl h₄
    · exact .inr (.inl hgI)
    · exact False.elim (ht heo)

theorem input_near {f' g' t' q' d' : Sym2 V}
    (Y : C.GuardArm (tri u w y) s(u,w) s(v,w) f g t q d)
    (Z : C.GuardArm (tri u w y) s(u,w) s(v,w) f' g' t' q' d')
    (hY : Disjoint {s(u,v),s(u,w),s(v,w)} ({f,g,t} : Finset _))
    (hZ : Disjoint {s(u,v),s(u,w),s(v,w)} ({f',g',t'} : Finset _))
    (hne : q ≠ q') (hpair : C.Paired d d') :
    Near (tri u v x) (tri u w y) d ∨ Near (tri u v x) (tri u w y) d' := by
  by_contra! hn
  obtain ⟨z,⟨s,A⟩,hz,_⟩ := (C.basic_tips_three J.lengths.long).avoid y y
  by_cases hs : s = q
  · exact J.exchange h R Z (hpair.symm.distant h.feasible hn.2 hn.1) hZ A hz (hs.symm ▸ hne)
  exact J.exchange h R Y (hpair.distant h.feasible hn.1 hn.2) hY A hz hs

end Tuza.ColorPlan.FanGate
