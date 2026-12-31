import Tuza.EqualTargets
import Tuza.LooseEdges

/-! # A short demand cannot use a second single in a basic contact -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ : V}

def QuietSides (F : GroupFamily (Sym2 V)) (G : SimpleGraph V) (S : Finset (Sym2 V))
    (f : Sym2 V) : Prop :=
  ∀ e ∈ S, e ≠ f → ∀ T, {T} ∈ F → ∀ a ∈ T, ∀ r, r ∉ extended G F →
    {e,a,r} ∉ triangles G

include h in
theorem Giant.quiet (A : C.Giant S f e m a r i) : QuietSides F G S f := by
  intro k hk hn T ht b hb t hout htri
  have hw : C.BasicKey k t := ⟨hout,b,C.single_nonbase h.feasible ht hb,htri⟩
  rw [A.face,mem_insert,mem_insert,mem_singleton] at hk
  rcases hk.resolve_left hn with rfl|rfl
  · have he := A.unique t hw
    subst t
    have hab : a ≠ b := (A.side h.feasible).miss h.feasible ht hb |>.symm
    have h₁ : {k,r,a} ∈ triangles G := by rw [pair_comm r a]; exact A.triangle
    have h₂ : {k,r,b} ∈ triangles G := by rw [pair_comm r b]; exact htri
    by_cases hh : ({k,r,a} : Finset _) = {k,r,b}
    · have ha : a ∈ ({k,r,b} : Finset _) := by rw [← hh]; simp
      rw [mem_insert,mem_insert,mem_singleton] at ha
      exact hab ((ha.resolve_left ((A.side h.feasible).miss h.feasible A.single A.second).symm)
        |>.resolve_left ((A.side h.feasible).avoid_outer A.outer))
    exact contact_partner_ne h₁ h₂ hh rfl rfl rfl
  · exact A.empty t hw

include h in
theorem QuietSides.cross (B : QuietSides F G (tri u w y) s(u,w))
    (ht : {tri u w y} ∈ F) (hs : {tri u v x} ∈ F) {z : V} (hz : z = v ∨ z = x)
    (hr : s(z,y) ∈ G.edgeSet) (ho : s(z,y) ∉ extended G F) : False := by
  have hT := (h.feasible.valid _ ht).subset (mem_singleton_self _)
  have hS := (h.feasible.valid _ hs).subset (mem_singleton_self _)
  have huy : s(u,y) ∈ tri u w y := by simp [book_sides]
  have huz : s(u,z) ∈ tri u v x := by rcases hz with rfl|rfl <;> simp [book_sides]
  have hn : s(u,y) ≠ s(u,w) := by
    have := tri_distinct hT
    rw [ne_eq,Sym2.eq_iff]
    grind only
  apply B _ huy hn _ hs _ huz _ ho
  have hty : G.Adj u y := triangle_subset_edges G hT huy
  have htz : G.Adj u z := triangle_subset_edges G hS huz
  have hzy : G.Adj z y := hr
  rw [insert_comm,← book_sides]
  exact triangle_mem G htz hzy hty.symm

include h in
/-- For an exterior contact not using the joining red, the tip
avoids both singles. This also applies to an option on a short side. -/
theorem SideContact.outer_tip (J : C.PriorityJoin (tri u v x) (tri u w y) s(u,v) s(u,w) s(v,w))
    (B : QuietSides F G (tri u w y) s(u,w))
    (A : C.SideContact (tri u v x) s(u,v) e a r)
    (hr : r ∉ extended G F) (hrt : r ≠ s(v,w)) (_hn : [u,v,w,x,y].Nodup)
    (he : e = s(α,β)) (ha : a = s(α,γ)) (hred : r = s(β,γ)) :
    γ ∉ [u,v,w,x,y] := by
  subst e a r
  have h₁ := A.side
  have h₂ := A.out h.feasible J.left
  have h₃ := A.out h.feasible J.right
  have h₄ := A.avoid_outer J.outer
  have h₅ : β = v ∨ β = x → γ ≠ y := by
    intro hh heq
    subst γ
    exact B.cross h J.right J.left hh (triangle_subset_edges G A.triangle (by simp)) hr
  have ht := A.triangle
  rw [← book_sides] at ht
  have h₆ := tri_distinct ht
  clear * - h₁ h₂ h₃ h₄ h₅ h₆ hrt
  simp only [OffPriority,book_sides,mem_insert,mem_singleton,ne_eq,Sym2.eq_iff,
    List.mem_cons,List.not_mem_nil] at *
  grind (splits := 16) only

end Tuza.ColorPlan

