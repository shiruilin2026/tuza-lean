import Tuza.Guard
import Tuza.OptionPair

/-! # The two base contacts certifying a dispensable opposite incidence (§13.5–6) -/
namespace Tuza.ColorPlan
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {I J K : PageGroup (Sym2 V)}
  {u v x w y b r i j p q : V} {d e : Sym2 V}

abbrev GuardLink (C : ColorPlan G F) (u v x w y : V) :=
  C.PriorityJoin (tri u v x) (tri u w y) s(u,v) s(u,w) s(v,w)

structure GuardCertificate (C : ColorPlan G F) (u v x w y : V)
    (a d r b e s : Sym2 V) : Prop where
  first : C.SideBase (tri u w y) s(u,w) s(u,y) a d r
  second : C.SideBase (tri u w y) s(u,w) s(w,y) b e s
  pair : C.Paired d e
  diff : r ≠ s
  left : r ≠ s(v,w)
  right : s ≠ s(v,w)
  distant : ¬C.OrdinarySpoke s(x,w) →
    C.Distant (tri u v x) (tri u w y) d ∧ C.Distant (tri u v x) (tri u w y) e

namespace GuardLink
variable (M : C.GuardLink u v x w y)

theorem through_w (M : C.GuardLink u v x w y) (hn : ¬C.OrdinarySpoke s(x,w))
    (h : IsFeasible (triangles G) F) (hb : I ∈ books (F \ C.B))
    (hf : s(w,b) ∈ fixedEdges I) (hd : d ∈ closings G I) : v ∉ d ∧ x ∉ d := by
  have ho := h.mono (show F \ C.B ⊆ F from sdiff_subset)
  constructor
  · intro hv
    have hwv := (ho.tip_spoke hb hf hd hv).1
    rw [Sym2.eq_swap] at hwv
    exact M.outer (mem_union_left _ (in_old_support (support_subset_occupied (mem_filter.mp hb).1 hwv)))
  intro hx
  obtain ⟨hxw,hnc⟩ := ho.tip_spoke hb hf hd hx
  rw [Sym2.eq_swap (a := w) (b := x)] at hxw hnc
  exact hn ⟨I,hb,hxw,hnc⟩

theorem ne (M : C.GuardLink u v x w y) (h : IsFeasible (triangles G) F) :
    tri u v x ≠ tri u w y :=
  fun he => disjoint_left.mp (M.separate h) M.first (he ▸ M.first)

theorem inputs_away
    (M : C.GuardLink u v x w y) (hn : ¬C.OrdinarySpoke s(x,w))
    (h : IsOptimal (triangles G) F) (ho : IsOptimal (triangles G) H) (hsub : F \ C.B ⊆ H)
    (hwr : s(v,w) ∉ occupied H) (hk : K ∈ books H)
    (A : Side G H (tri u w y) I K i p r d)
    (B : Side G H (tri u w y) J K j q b e)
    (hj : J ∈ books (F \ C.B))
    (ha : s(i,p) = s(u,y)) (hb : s(j,q) = s(w,y))
    (hd : d ∉ core H) (he : e ∉ core H) (hpages : ∀ z ∈ K, d ∈ z ∨ e ∈ z)
    (hap : Apart d e) (hbase : Apart s(i,r) s(j,b))
    (hdis : Disjoint (tri i p r) (tri j q b))
    (hY : Disjoint (tri u v w) (tri i p r)) (hZ : Disjoint (tri u v w) (tri j q b)) :
    ¬Near (tri u v x) (tri u w y) d ∧ ¬Near (tri u v x) (tri u w y) e := by
  have hs := hsub (C.single_ordinary M.left)
  have ht := hsub (C.single_ordinary M.right)
  have hW : tri u v w ∈ triangles G := by rw [book_sides]; exact M.contact
  have hrb := A.distinct_tip ho.feasible ht B hdis
  have hvr : v ≠ r := by
    intro heq
    have hv := triangle_ends A.contact (show s(u,y) ∈ _ by rw [← ha]; simp [tri])
      (tip_edge _ _ _) (by simp : u ∈ _) (by simp [heq] : v ∈ _) (tri_distinct hW).1
    exact disjoint_left.mp hY (by simp [tri] : s(u,v) ∈ _) hv
  have hvb : v ≠ b := by
    intro heq
    have hv := triangle_ends B.contact (tip_edge _ _ _)
      (show s(w,y) ∈ _ by rw [← hb]; simp [tri]) (by simp [heq] : v ∈ _)
      (by simp : w ∈ _) (tri_distinct hW).2.1
    exact disjoint_left.mp hZ (by simp [tri] : s(v,w) ∈ _) hv
  rcases Sym2.eq_iff.mp ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases Sym2.eq_iff.mp hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨hvd,hxd⟩ := IsOptimal.guard_u ho.feasible hs A
    obtain ⟨hve,hxe⟩ := through_w M hn h.feasible hj B.base B.closing
    exact ⟨far_of_ends ho.feasible ht A hvd hxd,far_of_ends ho.feasible ht B hve hxe⟩
  · obtain ⟨hvd,hxd⟩ := IsOptimal.guard_u ho.feasible hs A
    have hve := ho.guard_v_second hW hwr B
    have hxe := fun hx => ho.guard_x_y_second hs ht hW hwr hk A B hd he hpages hap
      hx hvd hve hvr hvb hrb (ne M h.feasible)
    exact ⟨far_of_ends ho.feasible ht A hvd hxd,far_of_ends ho.feasible ht B hve hxe⟩
  · have hvd := ho.guard_v_first ht hW hwr A hd hvr
    obtain ⟨hve,hxe⟩ := through_w M hn h.feasible hj B.base B.closing
    have hxd := fun hx => ho.guard_x_y_first hs ht hW hwr hk A B hd he hpages hap
      hx hvd hve hvr hvb hrb (ne M h.feasible)
    exact ⟨far_of_ends ho.feasible ht A hvd hxd,far_of_ends ho.feasible ht B hve hxe⟩
  · exact False.elim (hbase j (by simp) (by simp))

theorem certificate_of_branch
    {i₀ : tri u w y} {p : tri u w y → Finset (Sym2 V)} {κ a b c : tri u w y → Sym2 V}
    (M : C.GuardLink u v x w y)
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
    (B : C.Branch (tri u w y) i₀ p κ a b c)
    (hi₀ : i₀.val = s(u,w)) (hp₀ : p i₀ = tri u v w) (hb₀ : b i₀ = s(v,w)) :
    ∃ a d r b e s, C.GuardCertificate u v x w y a d r b e s := by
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
  have ha := B.calls i hi
  have hb := B.calls j hj
  obtain ⟨hpair,hbases⟩ := B.paired i hi j hj hij
  have ha' := B.arm hi
  have hb' := B.arm hj
  rw [hi₀,hκ] at ha' hb'
  refine ⟨a i,c i,b i,a j,c j,b j,
    ⟨ha'.demand,ha'.diff,ha'.triad,ha,B.red i⟩,
    ⟨hb'.demand,hb'.diff,hb'.triad,hb,B.red j⟩,hpair,
    (C.tag_separation h.feasible (B.tag i) (B.tag j) (B.trans.1.ne hij)).1,
    (C.tag_separation h.feasible htag ha'.tag ha'.distinct).1.symm,
    (C.tag_separation h.feasible htag hb'.tag hb'.distinct).1.symm,?_⟩
  intro hnsp
  obtain ⟨H,ho,hsub,hout,hcore,_⟩ := C.expose_tracked h M.right B.trans B.red B.eq
  have hd := hcore i _ ha
  have he := hcore j _ hb
  have hn := C.nonavoidable_pair h M.right B.trans B.blue B.red B.eq ho hsub hout hinj hij ha hb
  obtain ⟨K,hK,hdK,heK,hall,_⟩ := ho.feasible.blocked_at hd he hn
  obtain ⟨I,_,i₁,i₂,z,A,hA,hA',hp⟩ := ha.at_side hsub i.property
    (B.trans.2 i).1 (B.eq i) (hout i) hdK
  obtain ⟨J,hJ,j₁,j₂,z',A',hB,hB',hp'⟩ := hb.at_side hsub j.property
    (B.trans.2 j).1 (B.eq j) (hout j) heK
  have hdis := B.trans.separated h M.right hij
  have hY := B.trans.separated h M.right hi.symm
  have hZ := B.trans.separated h M.right hj.symm
  rw [hp,hp'] at hdis
  rw [hp₀,hp] at hY
  rw [hp₀,hp'] at hZ
  rw [← hA',← hB'] at hbases
  obtain ⟨h₁,h₂⟩ := inputs_away M hnsp h ho hsub (hb₀ ▸ hout i₀) hK A A' hJ hA hB
    hd he hall hpair.ends hbases hdis hY hZ
  exact ⟨hpair.distant h.feasible h₁ h₂,hpair.symm.distant h.feasible h₂ h₁⟩

theorem certificate (M : C.GuardLink u v x w y)
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
    (hd : C.Dispensable (tri u w y) (tri u v w))
    : ∃ a d r b e s, C.GuardCertificate u v x w y a d r b e s := by
  obtain ⟨hpartner,p,κ,hp,i₀,hp₀⟩ := hd
  obtain ⟨a,b,c,B⟩ := C.branch_at h M.right hp hinj i₀ (by rwa [hp₀])
  have hi : i₀.val ∈ tri u v w := by rw [← hp₀,B.eq]; simp
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at hi
  have hu : s(u,v) ∈ tri u v x := by simp [tri]
  have hn : i₀.val ≠ s(u,v) := fun he =>
    disjoint_right.mp (M.separate h.feasible) i₀.property (he.symm ▸ hu)
  have hn' : i₀.val ≠ s(v,w) := fun he => C.tag_out h.feasible (z := s(v,w)) (l' := s(v,w)) (.inl ⟨M.outer,rfl⟩)
    (IsFeasible.single_sub (C.single_ordinary M.right) (he ▸ i₀.property))
  have hi₀ := (hi.resolve_left hn).resolve_right hn'
  have hb : b i₀ ∈ tri u v w := by rw [← hp₀,B.eq]; simp
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at hb
  have hout := C.red_out h.feasible (B.red i₀)
  have h₁ := IsFeasible.single_sub (C.single_ordinary M.left) hu
  have h₂ := IsFeasible.single_sub (C.single_ordinary M.right) (by simp [tri] : s(u,w) ∈ _)
  have hb₀ := (hb.resolve_left (ne_of_mem_of_not_mem h₁ hout).symm).resolve_left
    (ne_of_mem_of_not_mem h₂ hout).symm
  exact certificate_of_branch M h hinj B hi₀ hp₀ hb₀

end GuardLink
end Tuza.ColorPlan
