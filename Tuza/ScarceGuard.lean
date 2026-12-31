import Tuza.ScarceTrade
import Tuza.BaseGuardCount

/-! # Guard certificates retaining the separation of both red classes -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t n : Sym2 V}
    {u v w x y z α β γ : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


structure MarkedGuard (C : ColorPlan G F) (u v x w y : V)
    (a d r b e s : Sym2 V) : Prop where
  first : C.SideBase (tri u w y) s(u,w) s(u,y) a d r
  second : C.SideBase (tri u w y) s(u,w) s(w,y) b e s
  pair : C.Paired d e
  left : r ≠ s(v,w)
  right : s ≠ s(v,w)
  separate : C.Separate r s

theorem tag_diff_separate (hf : IsFeasible (triangles G) F)
    (H : C.Tag r k) (J : C.Tag s l) (hn : k ≠ l) : C.Separate r s := by
  intro i hi hr hs
  rw [zone,ite_eq_left hi] at hr hs
  exact (C.tag_separation hf H J hn).2 i hi hr hs

theorem GuardLink.marked (M : C.GuardLink u v x w y)
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
    (hd : C.Dispensable (tri u w y) (tri u v w))
    : ∃ a d r b e s, C.MarkedGuard u v x w y a d r b e s := by
  obtain ⟨hpartner,p,κ,hp,i₀,hp₀⟩ := hd
  obtain ⟨a,b,c,B⟩ := C.branch_at h M.right hp hinj i₀ (by rwa [hp₀])
  have hi0 : i₀.val ∈ tri u v w := by rw [← hp₀,B.eq]; simp
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at hi0
  have hu : s(u,v) ∈ tri u v x := by simp [tri]
  have hn : i₀.val ≠ s(u,v) := fun he =>
    disjoint_right.mp (M.separate h.feasible) i₀.property (he.symm ▸ hu)
  have hn' : i₀.val ≠ s(v,w) := fun he => C.tag_out h.feasible (z := s(v,w)) (l' := s(v,w)) (.inl ⟨M.outer,rfl⟩)
    (IsFeasible.single_sub (C.single_ordinary M.right) (he ▸ i₀.property))
  have hi₀ := (hi0.resolve_left hn).resolve_right hn'
  have hb : b i₀ ∈ tri u v w := by rw [← hp₀,B.eq]; simp
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at hb
  have hout := C.red_out h.feasible (B.red i₀)
  have h₁ := IsFeasible.single_sub (C.single_ordinary M.left) hu
  have h₂ := IsFeasible.single_sub (C.single_ordinary M.right) (by simp [tri] : s(u,w) ∈ _)
  have hb₀ := (hb.resolve_left (ne_of_mem_of_not_mem h₁ hout).symm).resolve_left
    (ne_of_mem_of_not_mem h₂ hout).symm
  let i : tri u w y := ⟨s(u,y),tip_edge _ _ _⟩
  let j : tri u w y := ⟨s(w,y),by simp [tri]⟩
  have ht := tri_distinct ((h.feasible.valid _ M.right).subset (mem_singleton_self _))
  have hi : i ≠ i₀ := by
    intro heq
    have hh := (congrArg Subtype.val heq).trans hi₀
    change s(u,y) = s(u,w) at hh
    rw [Sym2.eq_iff] at hh
    grind only
  have hj : j ≠ i₀ := by
    intro heq
    have hh := (congrArg Subtype.val heq).trans hi₀
    change s(w,y) = s(u,w) at hh
    rw [Sym2.eq_iff] at hh
    grind only
  have hij : i ≠ j := by
    intro heq
    have hh : s(u,y) = s(w,y) := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at hh
    grind only
  have hκ : κ i₀ = s(v,w) := (C.tag_exterior M.outer (q := κ i₀) (hb₀ ▸ B.tag i₀)).symm
  have htag : C.Tag s(v,w) s(v,w) := .inl ⟨M.outer,rfl⟩
  have ha := B.arm hi
  have hb := B.arm hj
  rw [hi₀,hκ] at ha hb
  exact ⟨a i,c i,b i,a j,c j,b j,
    ⟨ha.demand,ha.diff,ha.triad,B.calls i hi,B.red i⟩,
    ⟨hb.demand,hb.diff,hb.triad,B.calls j hj,B.red j⟩,
    (B.paired i hi j hj hij).1,
    (C.tag_separation h.feasible htag ha.tag ha.distinct).1.symm,
    (C.tag_separation h.feasible htag hb.tag hb.distinct).1.symm,
    tag_diff_separate h.feasible (B.tag i) (B.tag j) (B.trans.1.ne hij)⟩

theorem NoBasicOff.empty (H : C.NoBasicOff S f) (he : e ∈ S) (hne : e ≠ f) :
    C.basicTriangles e = ∅ := by
  refine eq_empty_of_forall_notMem fun T ht => ?_
  obtain ⟨ht,a,ha,r,hr,rfl⟩ := C.mem_basicTriangles.mp ht
  exact H e he hne r ⟨hr,a,ha,ht⟩

include h hi

theorem PriorityBC.guard (A : C.PriorityBC S f) (W : C.CommonContact S T f g t)
    (ht : t ∉ extended G F) : ¬ C.Dispensable T {f,g,t} := by
  intro hd
  obtain ⟨e,he,hn,r,s,hr,hs,hne⟩ := A.options
  have hc := W.guard_options h hi ht hd he hn (fun k hk hkn _ => A.empty.empty hk hkn)
  rw [← card_exteriorOptions W.first he] at hc
  exact hne (card_le_one.mp hc _ (mem_exteriorOptions.mpr hr) _ (mem_exteriorOptions.mpr hs))

theorem PriorityP.guard (A : C.PriorityP S f) (W : C.CommonContact S T f g t)
    (ht : t ∉ extended G F) : ¬ C.Dispensable T {f,g,t} := by
  intro hd
  have J := W.join ht
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
  rw [← book_sides] at hd
  obtain ⟨_,_,_,_,_,_,B⟩ := GuardLink.certificate J h hi hd
  obtain ⟨r,hr,hr'⟩ := A.both
  have h₁ := tip_edge u v x
  have h₂ : s(v,x) ∈ tri u v x := by simp [book_sides]
  have h₃ : s(u,x) ≠ s(u,v) := by simp at hn; rw [ne_eq,Sym2.eq_iff]; grind only
  have h₄ : s(v,x) ≠ s(u,v) := by simp at hn; rw [ne_eq,Sym2.eq_iff]; grind only
  have h₅ : s(u,x) ≠ s(v,x) := by simp at hn; rw [ne_eq,Sym2.eq_iff]; grind only
  obtain ⟨a,d,U⟩ := hr'.side h₂ h₄
  obtain rfl := B.outer_only h hi J hn U hr'.1 (A.empty.empty h₁ h₃)
  exact C.exterior_pair h J.left J.first h₁ h₂ h₃.symm h₄.symm h₅ (J.basic h.feasible).any
    (.inr hr.2) (.inr hr'.2) hr.1

end
end Tuza.ColorPlan

