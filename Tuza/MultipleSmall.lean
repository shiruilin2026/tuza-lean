import Tuza.MultiplePrice

/-! # Remaining exclusions and permission prices for one or two exterior additions -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

include h hinj in
theorem CommonContact.guard_shared (W : C.CommonContact S T f g t)
    (ht : t ∉ extended G F) (hd : C.Dispensable T {f,g,t})
    (he : e ∈ S) (hef : e ≠ f) (hb : C.BasicKey e t)
    (hempty : ∀ k ∈ S, k ≠ f → k ≠ e → C.basicTriangles k = ∅) :
    C.exteriorBases e = ∅ := by
  rw [← card_eq_zero,← card_exteriorOptions W.first he,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro r hr
  have U := mem_exteriorOptions.mp hr
  obtain ⟨a,d,A⟩ := U.side he hef
  have J := W.join ht
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
  rw [← book_sides] at hd
  obtain ⟨_,_,_,_,_,_,M⟩ := GuardLink.certificate J h hinj hd
  rcases A.contact.side with rfl|rfl
  · obtain ⟨_,_,_,hw⟩ := hb
    obtain ⟨z,hz,hz'⟩ := common_vertex_in_triangle hw (by simp : s(u,x) ∈ _) (by simp : s(v,w) ∈ _)
    rw [Sym2.mem_iff] at hz hz'
    simp at hn
    grind only
  have hE : C.basicTriangles s(u,x) = ∅ := by
    apply hempty _ (tip_edge u v x)
    all_goals simp at hn; rw [ne_eq,Sym2.eq_iff]; grind only
  obtain rfl := M.outer_only h hinj J hn A U.1 hE
  exact C.basic_not_base h J.left he hb U.2

include h hinj in
theorem MultipleLengths.short_indispensable (A : C.MultipleLengths u v x)
    (hx : 1 ≤ (C.exteriorBases s(v,x)).card) (W : C.CommonContact (tri u v x) T s(u,x) g t)
    (ht : t ∉ extended G F) : ¬ C.Dispensable T {s(u,x),g,t} := by
  intro hd
  obtain ⟨hf,_,hne⟩ := A.arms h
  have hh := W.guard_multiple h hinj ht hd hf hne.symm A.bases
  rw [hh,card_empty] at hx
  omega

include h hinj in
theorem MultipleLengths.long_indispensable (A : C.MultipleLengths u v x)
    (hy : 2 ≤ (C.exteriorBases s(u,x)).card) (W : C.CommonContact (tri u v x) T s(v,x) g t)
    (ht : t ∉ extended G F) : ¬ C.Dispensable T {s(v,x),g,t} := by
  intro hd
  obtain ⟨_,he,hne⟩ := A.arms h
  have hh := W.guard_options h hinj ht hd he hne (by
    intro k hk hkf hke
    rw [book_sides,mem_insert,mem_insert,mem_singleton] at hk
    have heq := hk.resolve_right (by tauto)
    exact heq.symm ▸ A.gap)
  omega

end Tuza.ColorPlan

namespace Tuza.Credits

/-- Options with x+y at most two. The entries apply to the three
basic contacts after the graph exclusions have selected the price row. -/
def smallCharge (x y : ℕ) : ℚ :=
  if x + y ≤ 1 then 3*12 else
  if x = 0 then 12 + 2*9 else 9 + 2*(43/4)

theorem small_price (x y : ℕ) (_hxy : x ≤ y) (hc : x+y ≤ 2) :
    22 + 77/4 + 27/4 * (x + y : ℚ) + smallCharge x y ≤ 86 := by
  have h : (x + y : ℚ) ≤ 2 := by exact_mod_cast hc
  unfold smallCharge
  split
  · rename_i hn
    have h₁ : (x + y : ℚ) ≤ 1 := by exact_mod_cast hn
    linarith
  split <;> linarith

/-- The three permitted forms of the combined price on the long edge. -/
inductive JointPermission : ℚ → Prop where
  | paid {p} : p ≤ 5 + 9 → JointPermission p
  | split {p} : p ≤ 36 * (1 - 2 * phi 2) → JointPermission p
  | subset {p a b} : a ≤ 11/48 → b ≤ 1/4 →
      p ≤ 36 * (1 - (1-a)*(1-b)) → JointPermission p

theorem subset_permission {q : ℚ} (h : 39/116 ≤ q) :
    29*q ≥ 39/4 ∧ 13/24 ≤ q / (18/29) ∧ (1/2) * (1-q / (18/29)) ≤ 11/48 := by
  constructor
  · linarith
  constructor <;> linarith

theorem one_two_price {p q : ℚ} (hp : JointPermission p) (hq : q ≤ 9) :
    22 + 77/4 + 3*(27/4) + p + q ≤ 86 := by
  cases hp with
  | paid hh => linarith
  | split hh => linarith [shared_splits]
  | subset ha hb hh => linarith [subset_split ha hb]

/-- If the marked contact is the sole activation, the four block
vertices give a balanced split with probability one quarter. -/
theorem high_tail_discount {balanced paid : ℚ} (hb : 1/4 ≤ balanced)
    (hp : balanced + (1-balanced)/3 ≤ paid) :
    22 + 77/4 - 44/16 * paid ≤ 319/8 := by linarith

def highSmall (spoke : Bool) (y : ℕ) : ℚ :=
  if spoke then
    if y = 0 then 27 + 12 else
    if y = 1 then 18 + 5 + 9 + 12 else 18 + 2*5 + 9 + max 5 (18 - 72/32 - 39/4)
  else 27/4 * y + smallCharge 0 y

theorem high_small_price (spoke : Bool) (y : ℕ) (hy : y ≤ 2) :
    319/8 + highSmall spoke y ≤ 86 := by
  cases spoke
  · have hh := small_price 0 y (Nat.zero_le _) (by omega)
    simp only [highSmall,Bool.false_eq_true,↓reduceIte]
    norm_num at hh
    linarith
  rcases (show y = 0 ∨ y = 1 ∨ y = 2 by omega) with rfl|rfl|rfl <;> decide +kernel

end Tuza.Credits
