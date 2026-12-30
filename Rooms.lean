/- Two terms of accommodation. Lean 3.42.1 core only.
   Residents and rooms need not be finite for the abstract arguments.
   Each admissibility relation is known in advance. At most one household
   per room, no links other than the fixed households and noncollision. -/
namespace Rooms
universes u v
variables {A : Type u} {B : Type v}
def Plan (R : A → B → Prop) (f : A → B) :=
 (∀ x, R x (f x)) ∧ (∀ x y, f x = f y → x = y)
def Stable (R S : A → B → Prop) (U : A → Prop) :=
 ∃ f g, Plan R f ∧ Plan S g ∧ (∀ x, U x → g x = f x)
theorem all_fixed (R S : A → B → Prop) :
 Stable R S (λ _, true) ↔ ∃ f, Plan (λ a b, R a b ∧ S a b) f :=
begin
 split,
 { intro ex, cases ex with f ex, cases ex with g h,
   refine ⟨f,_,h.1.2⟩, intro x, refine ⟨h.1.1 x,_⟩,
   rw [← h.2.2 x trivial], exact h.2.1.1 x },
 { intro ex, cases ex with f h,
   exact ⟨f,f,⟨λ x,(h.1 x).1,h.2⟩,⟨λ x,(h.1 x).2,h.2⟩,λ _ _,rfl⟩ }
end

/- f gives a full plan for term one. In term two the residual households
   must still fit after removing the rooms retained by U. The auxiliary
   total function h has no requirements on U. -/
def Residual (S : A → B → Prop) (U : A → Prop) (f h : A → B) :=
 (∀ x, U x → S x (f x)) ∧
 (∀ x, ¬ U x → S x (h x)) ∧
 (∀ x y, ¬ U x → ¬ U y → h x = h y → x = y) ∧
 (∀ x y, ¬ U x → U y → h x ≠ f y)
theorem residual_iff (R S : A → B → Prop) (U : A → Prop)
 [decidable_pred U] :
 Stable R S U ↔ ∃ f h, Plan R f ∧ Residual S U f h :=
begin
 split,
 { intro ex, cases ex with f ex, cases ex with g p,
   refine ⟨f,g,p.1,_,λ x _,p.2.1.1 x,λ x y _ _,p.2.1.2 x y,_⟩,
   { intros x u, rw [← p.2.2 x u], exact p.2.1.1 x },
   { intros x y n u e, have eq := p.2.1.2 x y (e.trans (p.2.2 y u).symm),
     exact n (eq.symm ▸ u) } },
 { intro ex, cases ex with f ex, cases ex with h p,
   let g := λ x, if U x then f x else h x,
   have held : ∀ x,U x → g x = f x := λ x u, if_pos u,
   have other : ∀ x,¬ U x → g x = h x := λ x n, if_neg n,
   refine ⟨f,g,p.1,⟨_,_⟩,held⟩,
   { intro x, by_cases u : U x,
     { rw [held x u], exact p.2.1 x u },
     { rw [other x u], exact p.2.2.1 x u } },
   { intros x y e, by_cases a : U x,
     { by_cases b : U y,
       { rw [held x a,held y b] at e, exact p.1.2 x y e },
       { rw [held x a,other y b] at e, exact absurd e.symm (p.2.2.2.2 y x b a) } },
     { by_cases b : U y,
       { rw [other x a,held y b] at e, exact absurd e (p.2.2.2.2 x y a b) },
       { rw [other x a,other y b] at e, exact p.2.2.2.1 x y a b e } } } }
end

/- If the old plan occupied every room, every mover takes a room from a
   distinct old occupant who must also move. No surjectivity of g needed. -/
theorem companion (f g : A → B)
 (full : ∀ b,∃ y, f y = b) (inj : ∀ x y,g x = g y → x = y)
 (x : A) (move : f x ≠ g x) :
 ∃ y, y ≠ x ∧ f y = g x ∧ f y ≠ g y :=
begin
 cases full (g x) with y e,
 have ne : y ≠ x := λ same,move ((congr_arg f same.symm).trans e),
 exact ⟨y,ne,e,λ fixed,ne (inj y x (fixed.symm.trans e))⟩
end

/- If two distinct residents' only common room is the same, at least
   one of the two moves. Relations may have different other rooms. -/
theorem shared_only (R S : A → B → Prop) (f g : A → B)
 (p : Plan R f) (q : Plan S g) (x y : A) (different : x ≠ y)
 (b : B) (one : ∀ t, R x t → S x t → t = b)
 (two : ∀ t, R y t → S y t → t = b) :
 ¬ (f x = g x ∧ f y = g y) :=
begin
 intro e,
 have a : S x (f x), { rw [e.1],exact q.1 x },
 have c : S y (f y), { rw [e.2],exact q.1 y },
 exact different (p.2 x y ((one _ (p.1 x) a).trans (two _ (p.1 y) c).symm))
end

/- A vacant room breaks the proposed universal two-mover claim.
   The unique resident moves from false to true. -/
theorem vacancy : ∃ f g : unit → bool,
 (∀ x y,g x = g y → x = y) ∧ f () ≠ g () ∧
 ¬ ∃ y, y ≠ () ∧ f y ≠ g y :=
begin
 refine ⟨λ _,ff,λ _,tt,_,λ h,bool.no_confusion h,_⟩,
 { intros x y e, cases x, cases y, refl },
 { intro ex, cases ex with y p, cases y, exact p.1 rfl }
end
end Rooms
