/- 谁有时间成为公民？　《法哲学原理》重构研究
   Right.lean | Lean 3.42.1 | no explicit imports
   Definitions and bridge assumptions are editorial decisions.
   The English comments locate the models. See Volume III for the arguments.
   Each 'theorem' is a mathematical statement, not a philosopher's score.
-/

/- §§ 5–7, 15, 22–29. Two impoverished tests of choice.
   A menu of permitted outcomes and authorship of a rule are distinguished.
   Neither is offered as a definition of Hegel's rational will. -/
namespace Will
universes u v w
variables {A : Type u} {M : Type v} {T : Type w}
def Access (offer : M → A → Prop) (rule : T → M) :=
 ∀ a,∃ t,offer (rule t) a
def Fixes (rule : T → M) := ∀ x y,rule x=rule y
def Revises (offer : M → A → Prop) (rule : T → M) :=
 ∃ x y a,offer (rule x) a ∧ ¬ offer (rule y) a
theorem difference (offer : M → A → Prop) (rule : T → M) (h : Revises offer rule) :
 ¬ Fixes rule :=
begin
 intro no,cases h with x h,cases h with y h,cases h with a ha,
 apply ha.2,rw [← no x y],exact ha.1
end
theorem abundance : ∃ offer : bool → bool → Prop,∃ rule : bool → bool,
 Access offer rule ∧ Fixes rule ∧ ¬ Revises offer rule :=
begin
 let o : bool → bool → Prop := λ m a,m=tt ∨ a=ff,
 let f : bool → bool := λ _,tt,
 have h : Fixes f := λ _ _,rfl,
 exact ⟨o,f,λ _,⟨ff,or.inl rfl⟩,h,λ r,difference o f r h⟩
end
theorem formal_change : ∃ offer : bool → bool → Prop,∃ rule : bool → bool,
 ¬ Fixes rule ∧ ¬ Revises offer rule :=
begin
 refine ⟨λ _ a,a=tt,id,λ h,bool.no_confusion (h ff tt),_⟩,
 intro h,cases h with x h,cases h with y h,cases h with a ha,exact ha.2 ha.1
end
-- More available endpoints, yet less control over the menu.
theorem nonmonotone :
 ∃ offer : bool → bool → Prop,∃ old new : bool → bool,
 (∀ t a,offer (old t) a → offer (new t) a) ∧
 (∃ t a,offer (new t) a ∧ ¬ offer (old t) a) ∧
 Revises offer old ∧ ¬ Revises offer new :=
begin
 let o : bool → bool → Prop := λ m a,m=tt ∨ a=ff,
 let f : bool → bool := λ _,tt,
 have gap : ¬ o ff tt := λ h,or.elim h (λ e,bool.no_confusion e) (λ e,bool.no_confusion e),
 exact ⟨o,id,f,λ _ _ _,or.inl rfl,⟨ff,tt,or.inl rfl,gap⟩,
  ⟨tt,ff,tt,or.inl rfl,gap⟩,λ h,difference o f h (λ _ _,rfl)⟩
end
-- When the set of proposed acts is indexed by a rule, the same proposal
-- can be accepted or rejected according to which rule is in force.
-- This lemma deliberately requires extensional equality, not names of rules.
theorem unchanged (offer : M → A → Prop) (rule : T → M) :
 ¬ Revises offer rule ↔ ∀ x y a,(offer (rule x) a ↔ offer (rule y) a) :=
begin
 split,
 { intros h x y a, split,
   { intro p,apply classical.by_contradiction,exact λ n,h ⟨x,y,a,p,n⟩ },
   { intro p,apply classical.by_contradiction,exact λ n,h ⟨y,x,a,p,n⟩ } },
 { intros h v,cases v with x v,cases v with y v,cases v with a v,
   exact v.2 ((h x y a).mp v.1) }
end
end Will

/- M1. §§ 29–40, 57, 71, 209. A holder, a recognizer, and the
   institution recording a status are three different roles. -/
namespace Standing
universes u v
variables {A : Type u} {B : Type v}
def Mutual (r : A → A → Prop) (x y : A) := r x y ∧ r y x
def UniversalStatus (eligible : A → Prop) (r : A → A → Prop) :=
 ∀ x y, eligible x → eligible y → r x y
def Closed (eligible : A → Prop) (r : A → A → Prop) :=
 ∀ x y, r x y → eligible x ∧ eligible y

theorem reciprocal {E : A → Prop} {r : A → A → Prop}
 (pub : UniversalStatus E r) {x y : A} (xok : E x) (yok : E y) : Mutual r x y :=
⟨pub x y xok yok,pub y x yok xok⟩

theorem unilateral : ∃ r : bool → bool → Prop,(∀ x,r x x) ∧ r ff tt ∧ ¬ Mutual r ff tt :=
⟨λ x y, x=y ∨ x=ff, λ x,or.inl rfl,or.inr rfl,
 λ m, or.elim m.2 (λ e,bool.no_confusion e) (λ e,bool.no_confusion e)⟩

theorem thin_domain : ∃ E : bool → Prop,∃ r : bool → bool → Prop,
 UniversalStatus E r ∧ Closed E r ∧ E tt ∧ ¬ E ff ∧ ¬ r tt ff :=
⟨λ x,x=tt,λ x y,x=tt ∧ y=tt,λ x y h k,⟨h,k⟩,λ x y h,h,rfl,
 λ e,bool.no_confusion e,λ h,bool.no_confusion h.2⟩

theorem total_iff (E : A → Prop) (r : A → A → Prop) (p : UniversalStatus E r)
 (c : Closed E r) : (∀ x y,r x y) ↔ ∀ x,E x :=
⟨λ h x,(c x x (h x x)).1,λ e x y,p x y (e x) (e y)⟩

-- Predicates over registered categories and over persons. Two adjunctions
-- for direct and inverse images. These are set-level operations only.
def Sub (p q : A → Prop) := ∀ x,p x → q x
def Pull (e : A → B) (q : B → Prop) := λ x,q (e x)
def SomeIn (e : A → B) (p : A → Prop) := λ b,∃ x,e x=b ∧ p x
def AllIn (e : A → B) (p : A → Prop) := λ b,∀ x,e x=b → p x
theorem left_adj (e : A → B) (p : A → Prop) (q : B → Prop) :
 Sub (SomeIn e p) q ↔ Sub p (Pull e q) :=
begin
 split,
 { exact λ h x px,h _ ⟨x,rfl,px⟩ },
 { intros h b y, cases y with x hx, exact hx.1 ▸ (show q (e x),from h x hx.2) }
end
theorem right_adj (e : A → B) (p : A → Prop) (q : B → Prop) :
 Sub (Pull e q) p ↔ Sub q (AllIn e p) :=
begin
 split,
 { intros h b qb x eq, apply h x, change q (e x),rw [eq],exact qb },
 { exact λ h x hx,h _ hx x rfl }
end

def Readable (e : A → B) (p : A → Prop) := ∃ d : B → Prop,∀ x,d (e x) ↔ p x
theorem criterion (e : A → B) (p : A → Prop) :
 Readable e p ↔ Sub (SomeIn e p) (AllIn e p) :=
begin
 split,
 { intro d, cases d with d h, intros b some y ey, cases some with x hx,
   apply (h y).mp, rw [ey,← hx.1], exact (h x).mpr hx.2 },
 { intro h, exact ⟨SomeIn e p,λ x,⟨λ s,h _ s x rfl,λ px,⟨x,rfl,px⟩⟩⟩ }
end
-- Equal data can hide an administratively important distinction.
theorem two_files : ¬ Readable (λ (_ : bool),()) (λ x, x=tt) :=
begin
 intro v, have a := (criterion _ _).mp v,
 exact bool.no_confusion (a () ⟨tt,rfl,rfl⟩ ff rfl)
end

-- Recording every relevant answer does not by itself confer standing.
theorem disclosed_exclusion : ∃ p : bool → Prop, Readable id p ∧ ¬ p ff ∧ p tt :=
⟨λ x,x=tt,⟨λ x,x=tt,λ _,iff.rfl⟩,λ e,bool.no_confusion e,rfl⟩
end Standing

/- M2. §§ 41–81 and §§ 214–217. A single alienable title, with no shares.
   A publicly valid disposition is distinguished from physical possession,
   a promise, and the performance of a later obligation. -/
namespace Title
universes u v
variables {P : Type u} {G : Type v}
local attribute [instance] classical.prop_decidable
noncomputable def put (own : G → P) (item : G) (buyer : P) : G → P :=
λ x, if x=item then buyer else own x
structure Sale (P : Type u) (G : Type v) :=
(item : G) (seller buyer : P) (offer accept form alienable : Prop)
def Valid (own : G → P) (s : Sale P G) :=
 own s.item = s.seller ∧ s.offer ∧ s.accept ∧ s.form ∧ s.alienable
noncomputable def step (own : G → P) (s : Sale P G) :=
 if Valid own s then put own s.item s.buyer else own

theorem convey (own : G → P) (s : Sale P G) (v : Valid own s) :
 step own s s.item = s.buyer :=
by {unfold step, rw [if_pos v], unfold put, rw [if_pos rfl]}
theorem frame (own : G → P) (s : Sale P G) (x : G) (ne : x ≠ s.item) :
 step own s x = own x :=
begin
 unfold step, cases classical.em (Valid own s) with h h,
 { rw [if_pos h], unfold put, rw [if_neg ne] },
 { rw [if_neg h] }
end
theorem refusal (own : G → P) (s : Sale P G) (h : ¬ Valid own s) : step own s = own :=
by {unfold step,rw [if_neg h]}
theorem consent_gap : ∃ own : unit → bool, ∃ s : Sale bool unit,
 s.offer ∧ s.accept ∧ s.form ∧ own s.item=s.seller ∧ s.buyer ≠ s.seller ∧ step own s = own :=
begin
 let s : Sale bool unit := ⟨(),ff,tt,true,true,true,false⟩,
 refine ⟨λ _,ff,s,trivial,trivial,trivial,rfl,λ e,bool.no_confusion e,_⟩,
 exact refusal _ s (λ h,h.2.2.2.2)
end

theorem double_sale (own : G → P) (s t : Sale P G) (v : Valid own s)
 (same : t.item=s.item) (seller : t.seller=s.seller) (new : s.buyer ≠ s.seller) :
 step (step own s) t = step own s :=
begin
 apply refusal, intro second, apply new,
 have eq := second.1, rw [same,seller,convey own s v] at eq,exact eq
end

theorem preserves_validity (own : G → P) (s t : Sale P G) (diff : t.item ≠ s.item) :
 Valid (step own s) t ↔ Valid own t :=
by {unfold Valid,rw [frame own s t.item diff]}

theorem commute (own : G → P) (s t : Sale P G) (diff : t.item ≠ s.item) :
 step (step own s) t = step (step own t) s :=
begin
 cases classical.em (Valid own s) with vs ns,
 { cases classical.em (Valid own t) with vt nt,
   { have vs' := (preserves_validity own t s (ne.symm diff)).mpr vs,
     have vt' := (preserves_validity own s t diff).mpr vt,
     apply funext,intro x,cases classical.em (x=t.item) with xt xt,
     { subst x, rw [convey _ t vt',frame _ s _ diff,convey own t vt] },
     { rw [frame _ t x xt], cases classical.em (x=s.item) with xs xs,
       { subst x,rw [convey own s vs,convey _ s vs'] },
       { rw [frame _ s x xs,frame (step own t) s x xs,frame own t x xt] } } },
   { have nt' := λ h,nt ((preserves_validity own s t diff).mp h),
     rw [refusal _ t nt',refusal own t nt] } },
 { have ns' := λ h,ns ((preserves_validity own t s (ne.symm diff)).mp h),
   rw [refusal _ s ns',refusal own s ns] }
end
end Title

/- M3. §§ 61, 65–67. A stock of control over time. No attribution of
   a slavery verdict to any numerical coverage test. -/
namespace Hours
universes u v
variables {T : Type u} {I : Type v}
def Left (sell : I → T → Prop) := ∃ t,∀ i,¬ sell i t
def Limited (sell : I → T → Prop) := ∀ i,∃ t,¬ sell i t
def Whole (sell : I → T → Prop) := ∀ t,∃ i,sell i t

theorem reserved_time {sell : I → T → Prop} (h : Left sell) : Limited sell :=
exists.elim h (λ t ht,λ i,⟨t,ht i⟩)

theorem aggregate (sell : I → T → Prop) : Whole sell ↔ ¬ Left sell :=
begin
 split,
 { intros h x, cases x with t ht, cases h t with i hi, exact ht i hi },
 { intros h t, apply classical.by_contradiction, intro no,
   exact h ⟨t,λ i hi,no ⟨i,hi⟩⟩ }
end
theorem two_shifts : ∃ sell : bool → bool → Prop, Limited sell ∧ Whole sell :=
begin
 refine ⟨λ i t,t=i,_,λ t,⟨t,rfl⟩⟩,intro i, refine ⟨bnot i,_⟩, cases i; exact dec_trivial
end
-- Splitting or merging agreements cannot alter the aggregate test if the
-- occupied times do not change. The test is silent about the number of owners.
theorem subdivision {J : Type} (a : I → T → Prop) (b : J → T → Prop)
 (same : ∀ t, (∃ i,a i t) ↔ (∃ j,b j t)) : Whole a ↔ Whole b :=
⟨λ h t,(same t).mp (h t),λ h t,(same t).mpr (h t)⟩

def SingleHolder (sell : I → T → Prop) (holder : I → I) :=
 ∃ h,∀ t,∃ i,sell i t ∧ holder i=h

theorem split_holders : ∃ sell : bool → bool → Prop,
 Whole sell ∧ ¬ SingleHolder sell id :=
begin
 refine ⟨λ i t,t=i, λ t,⟨t,rfl⟩,_⟩, intro v, cases v with h mh,
 cases mh ff with a ha, cases mh tt with b hb,
 have s : ff = h := eq.trans ha.1 ha.2, have t : tt = h := eq.trans hb.1 hb.2,
 exact bool.no_confusion (s.trans t.symm)
end

-- At stage n the first n natural-number slots have been taken.
def free (n t : ℕ) := n ≤ t
theorem each_stage : ∀ n,∃ t,free n t := λ n,⟨n,nat.le_refl n⟩
theorem no_permanent : ¬ ∃ t,∀ n,free n t :=
λ h,exists.elim h (λ t ht,nat.lt_irrefl t (ht (t+1)))
theorem falling : ∀ m n,m ≤ n → ∀ t,free n t → free m t :=
λ m n h t k,nat.le_trans h k

-- With a fixed finite time budget the previous phenomenon cannot occur
-- if access only contracts. Give a finite bound on simultaneous exclusion.
theorem exhaustion (F : ℕ → T → Prop)
 (down : ∀ m n,m ≤ n → ∀ t,F n t → F m t)
 (lost : ∀ t,∃ n,¬ F n t) (l : list T) : ∃ n,∀ t,t ∈ l → ¬ F n t :=
begin
 induction l with x l ih,
 { exact ⟨0,λ t h,absurd h (list.not_mem_nil t)⟩ },
 cases ih with m rest, cases lost x with n miss,
 have h : ∃ k, m ≤ k ∧ n ≤ k,
 { cases @nat.le_total m n with mn nm,
   { exact ⟨n,mn,nat.le_refl _⟩ },
   { exact ⟨m,nat.le_refl _,nm⟩ } },
 cases h with k hk, refine ⟨k,_⟩, intros t ht f,
 cases (list.mem_cons_iff _ _ _).mp ht with eq tail,
 { subst t, exact miss (down n k hk.2 x f) },
 { exact rest t tail (down m k hk.1 t f) }
end

theorem bounded (F : ℕ → T → Prop)
 (down : ∀ m n,m ≤ n → ∀ t,F n t → F m t)
 (l : list T) (live : ∀ n,∃ t,t ∈ l ∧ F n t) : ∃ t,∀ n,F n t :=
begin
 apply classical.by_contradiction, intro no,
 have lost : ∀ t,∃ n,¬ F n t,
 { intro t, apply classical.by_contradiction, intro yes, apply no, refine ⟨t,_⟩,
   intro n, apply classical.by_contradiction, exact λ h,yes ⟨n,h⟩ },
 cases exhaustion F down lost l with n hn, cases live n with t ht,
 exact hn t ht.1 ht.2
end

theorem changing : ∃ F : bool → bool → Prop, (∀ n,∃ t,F n t) ∧ ¬ ∃ t,∀ n,F n t :=
begin
 refine ⟨λ n t,n=t,λ n,⟨n,rfl⟩,_⟩, intro h, cases h with t ht,
 exact bool.no_confusion ((ht ff).trans (ht tt).symm)
end
end Hours

/- M7. Meeting windows. A quorum of all the appointed members is
   a model assumption, not a theory of representation. -/
namespace Assembly
universes u v
variables {A : Type u} {T : Type v}
def Pairs (F : A → T → Prop) := ∀ x y,∃ t,F x t ∧ F y t
def Together (F : A → T → Prop) := ∃ t,∀ x,F x t
def Window (lo hi : A → ℕ) (i : A) (t : ℕ) := lo i ≤ t ∧ t ≤ hi i

theorem last_start (lo hi : A → ℕ) (k : A) (latest : ∀ i,lo i ≤ lo k)
 (h : Pairs (Window lo hi)) : Together (Window lo hi) :=
begin
 refine ⟨lo k,_⟩, intro i, cases h k i with t ht,
 exact ⟨latest i,nat.le_trans ht.1.1 ht.2.2⟩
end

theorem extremum (lo : A → ℕ) (l : list A) (a : A) :
 ∃ k,lo a ≤ lo k ∧ ∀ i, i ∈ l → lo i ≤ lo k :=
begin
 induction l with x l ih,
 { exact ⟨a,nat.le_refl _,λ i hi,absurd hi (list.not_mem_nil i)⟩ },
 cases ih with k hk, cases @nat.le_total (lo x) (lo k) with le ge,
 { refine ⟨k,hk.1,_⟩, intros i hi, cases (list.mem_cons_iff _ _ _).mp hi with e z,
   {subst i, exact le}, { exact hk.2 i z } },
 { refine ⟨x,nat.le_trans hk.1 ge,_⟩, intros i hi,
   cases (list.mem_cons_iff _ _ _).mp hi with e z,
   {subst i}, { exact nat.le_trans (hk.2 i z) ge } }
end

theorem interval_test (lo hi : A → ℕ) (l : list A) (a : A) (cov : ∀ i,i ∈ l) :
 Pairs (Window lo hi) ↔ Together (Window lo hi) :=
begin
 split,
 { intro p, cases extremum lo l a with k hk,
   exact last_start lo hi k (λ i,hk.2 i (cov i)) p },
 { intro g, cases g with t ht, exact λ x y,⟨t,ht x,ht y⟩ }
end

inductive Shift | dawn | noon | dusk
open Shift
def broken (x t : Shift) : Prop := t ≠ x
theorem fragmented : Pairs broken ∧ ¬ Together broken :=
begin
 split,
 { intros x y, cases x; cases y,
   { exact ⟨noon,λ h,by cases h,λ h,by cases h⟩ },
   { exact ⟨dusk,λ h,by cases h,λ h,by cases h⟩ },
   { exact ⟨noon,λ h,by cases h,λ h,by cases h⟩ },
   { exact ⟨dusk,λ h,by cases h,λ h,by cases h⟩ },
   { exact ⟨dawn,λ h,by cases h,λ h,by cases h⟩ },
   { exact ⟨dawn,λ h,by cases h,λ h,by cases h⟩ },
   { exact ⟨noon,λ h,by cases h,λ h,by cases h⟩ },
   { exact ⟨dawn,λ h,by cases h,λ h,by cases h⟩ },
   { exact ⟨dawn,λ h,by cases h,λ h,by cases h⟩ } },
 { intro h, cases h with t ht, exact ht t rfl }
end
end Assembly

/- M2, M4. A deliberately small semantics of conduct and transformation.
   Only mutually admissible moves are quantified over, not all physical acts.
   Actions are indexed by both parties; positions are defined, not discovered. -/
namespace Positions
universes u v
variables {A : Type u} {S : Type v}
def Duty (act owes : A → A → S → Prop) (a b : A) :=
 ∀ s,owes a b s → act a b s
def Claim (act owes : A → A → S → Prop) (b a : A) := Duty act owes a b
def LibertyOmit (act owes : A → A → S → Prop) (a b : A) :=
 ∃ s,owes a b s ∧ ¬ act a b s
theorem correlate (act owes : A → A → S → Prop) (a b : A) :
 Claim act owes b a ↔ Duty act owes a b := iff.rfl
theorem contrary (act owes : A → A → S → Prop) (a b : A) :
 LibertyOmit act owes a b ↔ ¬ Claim act owes b a :=
begin
 split,
 { intros w c, cases w with s hs,exact hs.2 (c s hs.1) },
 { intro no, apply classical.by_contradiction, intro none, apply no, intros s h,
   apply classical.by_contradiction,exact λ n,none ⟨s,h,n⟩ }
end
theorem vacuity (act owes : A → A → S → Prop) (a b : A)
 (none : ∀ s,¬ owes a b s) : Duty act owes a b ∧ Duty (λ i j s,¬ act i j s) owes a b :=
⟨λ s h,absurd h (none s),λ s h,absurd h (none s)⟩
theorem live (act owes : A → A → S → Prop) (a b : A) (h : ∃ s,owes a b s) :
 ¬ (Duty act owes a b ∧ Duty (λ i j s,¬ act i j s) owes a b) :=
begin intro d, cases h with s hs, exact d.2 s hs (d.1 s hs) end

def Power (move : A → S → S → Prop) (pos : A → S → Prop) (a b : A) (s : S) :=
 ∃ t,move a s t ∧ ¬ (pos b s ↔ pos b t)
def Immune (move : A → S → S → Prop) (pos : A → S → Prop) (b a : A) (s : S) :=
 ∀ t,move a s t → (pos b s ↔ pos b t)
theorem immunity (move : A → S → S → Prop) (pos : A → S → Prop) (a b : A) (s : S) :
 Immune move pos b a s ↔ ¬ Power move pos a b s :=
begin
 split,
 { intros h w, cases w with t ht,exact ht.2 (h t ht.1) },
 { intros h t ht,apply classical.by_contradiction,exact λ n,h ⟨t,ht,n⟩ }
end
theorem liberty_without_power :
 ∃ ok act : bool → bool → bool → Prop,∃ moves : bool → bool → bool → Prop,
 (∃ s,ok ff tt s) ∧ LibertyOmit act ok ff tt ∧ (∃ t,moves ff ff t) ∧
 ¬ Power moves (λ (_ : bool) (s : bool), s=tt) ff tt ff :=
begin
 refine ⟨λ _ _ _,true,λ _ _ _,false,λ _ s t,s=t,
   ⟨ff,trivial⟩,⟨ff,trivial,id⟩,⟨ff,rfl⟩,_⟩,
 apply (immunity _ _ _ _ _).mp, intros t eq,change ff=t at eq, subst t
end
end Positions

/- M4. §§ 90–104, 115–128, 132–140. Limited normative tests. -/
namespace Accountability
-- Four propositions are independent inputs. Causal contribution is not
-- a verdict; culpability can employ a broader foreseeability test.
structure Report :=
(cause knows foreseeable excuse : Prop)
def Culpable (r : Report) :=
 r.cause ∧ (r.knows ∨ r.foreseeable) ∧ ¬ r.excuse
def Knowing (r : Report) := r.cause ∧ r.knows ∧ ¬ r.excuse
theorem widen (r : Report) (h : Knowing r) : Culpable r :=
⟨h.1,or.inl h.2.1,h.2.2⟩
theorem difference : ∃ r,Culpable r ∧ ¬ Knowing r :=
⟨⟨true,false,true,false⟩,⟨trivial,or.inr trivial,id⟩,λ h,h.2.1⟩
theorem accident : ∃ r : Report, r.cause ∧ ¬ Culpable r :=
⟨⟨true,false,false,false⟩,trivial,λ h,or.elim h.2.1 id id⟩

-- Concrete truth of the adequacy test is indexed by a sparse report.
theorem unseen_excuse :
 ¬ ∃ judge : Prop → Prop → Prop → Prop,
    ∀ r : Report,judge r.cause r.knows r.foreseeable ↔ Culpable r :=
begin
 intro x, cases x with j hj,
 let a : Report := ⟨true,true,true,false⟩,
 let b : Report := ⟨true,true,true,true⟩,
 have ga := (hj a).mpr ⟨trivial,or.inl trivial,id⟩,
 have gb : Culpable b := (hj b).mp ga, exact gb.2.2 trivial
end

-- Priority is an extra premise. A model of collision with limited injury to
-- property, not a recommendation concerning a case under current law.
structure Need :=
(grave onlyMeans limitedLoss othersLife : Prop)
def Emergency (r : Need) := r.grave ∧ r.onlyMeans ∧ r.limitedLoss ∧ ¬ r.othersLife
def Admissible (r : Need) (consent : Prop) := consent ∨ Emergency r
theorem allowed_without_consent (r : Need) (no : ¬ r.othersLife)
 (a : r.grave) (b : r.onlyMeans) (c : r.limitedLoss) :
 Admissible r false := or.inr ⟨a,b,c,no⟩
theorem two_lives (r : Need) (conflict : r.othersLife) :
 ¬ Admissible r false :=
λ h,or.elim h id (λ e,e.2.2.2 conflict)
-- A uniform rule can be blind to one of the interests, even while
-- respecting consent in all cases; the narrower rule admits some conduct.
theorem consent_incomplete :
 ∃ a b : Need → Prop → Prop,
 (∀ r, a r true ∧ b r true) ∧
 (∀ r, ¬ Emergency r → (a r false ↔ b r false)) ∧
 (∃ r, Emergency r ∧ a r false ∧ ¬ b r false) :=
begin
 refine ⟨Admissible,λ _ c,c,λ r,⟨or.inl trivial,trivial⟩,_,_⟩,
 { intros r nr,exact ⟨λ h,or.elim h id nr,λ h,or.inl h⟩ },
 { let r : Need := ⟨true,true,true,false⟩,
   have e : Emergency r := ⟨trivial,trivial,trivial,id⟩,
   exact ⟨r,e,or.inr e,id⟩ }
end

-- Restoring a public status does not select a unique scale of suffering.
def Restore (wrong restored : Prop) (cost : ℕ) := wrong → restored ∧ cost > 0
theorem scale_gap : ∃ c d, c ≠ d ∧ Restore true true c ∧ Restore true true d :=
⟨1,2,dec_trivial,λ _,⟨trivial,dec_trivial⟩,λ _,⟨trivial,dec_trivial⟩⟩
end Accountability

/- §§ 158–181, especially 166, 171 and 177. A common household
   task and one public representative per period do not determine an
   assignment by sex. "Sex" is not a primitive of the scheduling model.
   Two actors are used to make the missing premise inspectable. -/
namespace Household
def Schedule (care publicDuty : bool → bool → Prop) :=
 (∀ t,∃ x,care t x) ∧ (∀ t,∃ x,publicDuty t x) ∧
 (∀ t x,¬ (care t x ∧ publicDuty t x))
def Fixed (role : bool → bool → Prop) := ∃ x,∀ t,role t x
def Turn (role : bool → bool → Prop) := ∀ x,∃ t,role t x
theorem standing_split : ∃ c p,Schedule c p ∧ Fixed c ∧ Fixed p ∧ ¬ Turn p :=
begin
 refine ⟨λ t x,x=ff,λ t x,x=tt,⟨λ _,⟨ff,rfl⟩,λ _,⟨tt,rfl⟩,_⟩,
  ⟨ff,λ _,rfl⟩,⟨tt,λ _,rfl⟩,_⟩,
 { intros t x h,exact bool.no_confusion ((eq.symm h.1).trans h.2) },
 { intro h,cases h ff with t ht,exact bool.no_confusion ht }
end
theorem rotation : ∃ c p,Schedule c p ∧ Turn c ∧ Turn p ∧ ¬ Fixed p :=
begin
 refine ⟨λ t x,x=t,λ t x,x≠t,⟨λ t,⟨t,rfl⟩,_,λ t x h,h.2 h.1⟩,
    λ x,⟨x,rfl⟩,_,_⟩,
 { intro t, refine ⟨bnot t,_⟩,cases t;exact dec_trivial },
 { intro x, refine ⟨bnot x,_⟩,cases x;exact dec_trivial },
 {intro w,cases w with x hx,exact hx x rfl}
end
-- A fully symmetric record cannot select a unique named member equivariantly
-- if the record admits an automorphism that fixes no possible nominee.
theorem anonymous {A X : Type} (rename : A → A) (swap : X → X) (d : X)
 (sym : swap d=d) (noFix : ∀ x,rename x ≠ x) :
 ¬ ∃ f : X → A,∀ y,f (swap y)=rename (f y) :=
begin
 intro w,cases w with f h,have e := h d,rw [sym] at e,exact noFix _ e.symm
end
theorem identical_record : ¬ ∃ f : unit → bool,∀ x,f x=bnot (f x) :=
anonymous bnot id () rfl (λ x,by cases x;exact dec_trivial)
-- A public rota needs extra structure, here a last-incumbent record.
theorem rotate_with_memory :
 ∃ f : bool → bool,(∀ x,f (bnot x)=bnot (f x)) ∧ (∀ x,f x ≠ x) :=
⟨bnot,λ _,rfl,λ x,by cases x;exact dec_trivial⟩
end Household

/- M5. §§ 182–208 and 230–256. An input graph; an arrow x→y
   means that operation of x requires y. Joint viability and start-up
   from independent sources answer different questions. -/
namespace Supply
universes u
variables {A : Type u}

inductive Path (edge : A → A → Prop) : A → A → Prop
| here (x) : Path x x
| next {x y z} : edge x y → Path y z → Path x z

theorem append {e : A → A → Prop} {x y z : A} (p : Path e x y) (q : Path e y z) :
 Path e x z :=
begin
 induction p with a i j k h r ih,
 {exact q}, {exact Path.next h (ih q)}
end
def Operate (e : A → A → Prop) (base active : A → Prop) (x : A) :=
 base x ∧ ∀ y,e x y → active y
def Viable (e : A → A → Prop) (base : A → Prop) (x : A) :=
 ∃ system : A → Prop, system x ∧ ∀ a,system a → Operate e base system a

theorem propagate {e : A → A → Prop} {base sys : A → Prop}
 (ok : ∀ a,sys a → Operate e base sys a) {x y : A}
 (path : Path e x y) (sx : sys x) : sys y :=
begin
 induction path with a i j k h r ih,
 {exact sx}, {exact ih ((ok i sx).2 j h)}
end

theorem cut (e : A → A → Prop) (base : A → Prop) (x : A) :
 Viable e base x ↔ ∀ y,Path e x y → base y :=
begin
 split,
 { intro v, cases v with sys h, intros y p,
   exact (h.2 _ (propagate h.2 p h.1)).1 },
 { intro h, refine ⟨Path e x,Path.here x,_⟩,
   intros a p, exact ⟨h a p,λ b ab,append p (Path.next ab (Path.here b))⟩ }
end
theorem fixed (e : A → A → Prop) (base : A → Prop) (x : A) :
 Viable e base x ↔ Operate e base (Viable e base) x :=
begin
 split,
 { intro w, cases w with s h, have g := h.2 x h.1,
   exact ⟨g.1,λ y v,⟨s,g.2 y v,h.2⟩⟩ },
 { intro h,apply (cut e base x).mpr, intros y p, cases p with a i j k edge rest,
   { exact h.1 }, {exact (cut e base _).mp (h.2 _ edge) _ rest} }
end
def ExceptOne (y : A) := λ a,a ≠ y
theorem dependency_test (e : A → A → Prop) (x y : A) :
 ¬ Viable e (ExceptOne y) x ↔ Path e x y :=
begin
 split,
 { intro fail, apply classical.by_contradiction, intro no,
   apply fail, apply (cut _ _ _).mpr, intros t p eq, subst t, exact no p },
 { intros p v,exact (cut _ _ _).mp v y p rfl }
end

-- The least iterative construction can require a seed even where a
-- self-supporting system exists. The cycle below has no source.
def boot (e : A → A → Prop) (base : A → Prop) : ℕ → A → Prop
| 0 := λ _,false
| (n+1) := Operate e base (boot n)
def cycle (x y : bool) := y = bnot x
theorem cold : (∀ x,Viable cycle (λ _,true) x) ∧
 (∀ n x,¬ boot cycle (λ _,true) n x) :=
begin
 split,
 { exact λ x,⟨λ _,true,trivial,λ _ _,⟨trivial,λ _ _,trivial⟩⟩ },
 { intro n,induction n with n ih, { exact λ _ h,h },
   { intros x h,change Operate cycle (λ _,true) (boot cycle (λ _,true) n) x at h,
     exact ih _ (h.2 (bnot x) rfl) } }
end

-- Removing a mandatory dependency cannot destroy viability.
theorem relax {e f : A → A → Prop} {b : A → Prop} {x : A}
 (less : ∀ i j,f i j → e i j) (h : Viable e b x) : Viable f b x :=
begin cases h with sys v,exact ⟨sys,v.1,λ i hi,⟨(v.2 i hi).1,λ j w,(v.2 i hi).2 j (less i j w)⟩⟩ end
end Supply

/- M5. §245. Output and purchasing capacity are measured in equal units.
   This is a static conditional balance, not econometrics and not a claim
   that every job creates excess supply. -/
namespace Stock
def Excess (q d : ℕ) := d < q
theorem gap (q d add buy : ℕ) (old : Excess q d) (low : buy ≤ add) :
 Excess (q+add) (d+buy) :=
begin
 have h : d + buy < q + buy := nat.add_lt_add_right old buy,
 exact nat.lt_of_lt_of_le h (nat.add_le_add_left low q)
end

theorem reversal : ∃ q d add buy : ℕ, Excess q d ∧ add > 0 ∧
 ¬ Excess (q+add) (d+buy) ∧ add < buy :=
begin
 refine ⟨3,2,1,2,_,_,_,_⟩,
 {change 2<3,exact dec_trivial}, {exact dec_trivial},
 {change ¬ (2+2<3+1),exact dec_trivial}, {exact dec_trivial}
end

def NeedMet (income line : bool → ℕ) := ∀ i,line i ≤ income i
def Total (income : bool → ℕ) := income ff + income tt
def skew : bool → ℕ
| ff := 0
| tt := 4
def spread : bool → ℕ := λ _,2

theorem equal_totals : Total skew = Total spread ∧ NeedMet spread spread ∧ ¬ NeedMet skew spread :=
begin
 refine ⟨rfl,λ i,nat.le_refl _,_⟩,intro h,have z : 2 ≤ 0 := h ff,
 exact absurd z dec_trivial
end
theorem affluence : ∃ rich poor : bool → ℕ,Total poor < Total rich ∧
 NeedMet poor spread ∧ ¬ NeedMet rich spread :=
begin
 let rich : bool → ℕ := λ i, if i=ff then 1 else 9,
 refine ⟨rich,spread,_,λ _,nat.le_refl _,_⟩,
 { change 4 < 10,exact dec_trivial },
 { intro m,have e : 2 ≤ 1 := m ff, exact absurd e dec_trivial }
end

-- Foreign populations cannot be discarded when testing the same universal target.
theorem expand {A : Type} (home ok : A → Prop) :
 (∀ a,ok a) ↔ (∀ a,home a → ok a) ∧ (∀ a,¬ home a → ok a) :=
begin
 split, {exact λ h,⟨λ a _,h a,λ a _,h a⟩},
 {intros g a, exact or.elim (classical.em (home a)) (g.1 a) (g.2 a)}
end
end Stock

/- M6. One indivisible slot per claimant. A finite Hall theorem in collision form.
   The proof below uses the Lean core, not a library formulation of Hall.
   A set is a predicate. "Finite" is given by a covering list, possibly with duplicates. -/
namespace Slots
universes u v
variables {A : Type u} {B : Type v}
local attribute [instance] classical.prop_decidable

def OneOne (D : A → Prop) (f : A → B) : Prop :=
∀ x, D x → ∀ y, D y → f x = f y → x = y

def OntoSelf (D : A → Prop) : Prop :=
∀ g : A → A, (∀ x, D x → D (g x)) → OneOne D g →
∀ a, D a → ∃ x, D x ∧ g x = a

-- Removing one vertex from a self-injection. Bypass it along the outgoing edge.
theorem insert_onto (D : A → Prop) (p : A) (h : OntoSelf (λ x, D x ∧ x ≠ p)) :
 OntoSelf D :=
begin
 intros f into inj a da,
 by_cases dp : D p,
 { let g : A → A := λ x, if f x = p then f p else f x,
   have ig : ∀ x, D x ∧ x ≠ p → D (g x) ∧ g x ≠ p,
   { intros x dx, dsimp [g], by_cases fx : f x = p,
     { rw [if_pos fx], exact ⟨into p dp, λ fp, dx.2 (inj x dx.1 p dp (fx.trans fp.symm))⟩ },
     { rw [if_neg fx], exact ⟨into x dx.1,fx⟩ } },
   have jg : OneOne (λ x, D x ∧ x ≠ p) g,
   { intros x dx y dy e, dsimp [g] at e,
     by_cases fx : f x = p,
     { rw [if_pos fx] at e, by_cases fy : f y = p,
       { exact inj x dx.1 y dy.1 (fx.trans fy.symm) },
       { rw [if_neg fy] at e, exact absurd (inj y dy.1 p dp e.symm) dy.2 } },
     { rw [if_neg fx] at e, by_cases fy : f y = p,
       { rw [if_pos fy] at e, exact absurd (inj x dx.1 p dp e) dx.2 },
       { rw [if_neg fy] at e, exact inj x dx.1 y dy.1 e } } },
   by_cases ap : a = p,
   { subst a, by_cases fp : f p = p,
     { exact ⟨p,dp,fp⟩ },
     { cases h g ig jg (f p) ⟨into p dp,fp⟩ with x hx,
       by_cases fx : f x = p,
       { exact ⟨x,hx.1.1,fx⟩ },
       { have e := hx.2, dsimp [g] at e, rw [if_neg fx] at e,
         exact absurd (inj x hx.1.1 p dp e) hx.1.2 } } },
   { cases h g ig jg a ⟨da,ap⟩ with x hx,
     have e := hx.2, dsimp [g] at e, by_cases fx : f x = p,
     { rw [if_pos fx] at e, exact ⟨p,dp,e⟩ },
     { rw [if_neg fx] at e, exact ⟨x,hx.1.1,e⟩ } } },
 { have ne : ∀ x, D x → x ≠ p := λ x dx e, dp (e ▸ dx),
   cases h f (λ x dx,⟨into x dx.1,ne _ (into x dx.1)⟩)
     (λ x dx y dy,inj x dx.1 y dy.1) a ⟨da,ne a da⟩ with x hx,
   exact ⟨x,hx.1.1,hx.2⟩ }
end

theorem finite_onto (l : list A) (D : A → Prop) (cov : ∀ x,D x → x ∈ l) :
 OntoSelf D :=
begin
 induction l with p l ih generalizing D,
 { intros g m j x dx, exact absurd (cov x dx) (list.not_mem_nil x) },
 { apply insert_onto D p, apply ih, intros x dx,
   exact or.resolve_left ((list.mem_cons_iff _ _ _).mp (cov x dx.1)) dx.2 }
end

def Near (R : A → B → Prop) (S : A → Prop) (b : B) := ∃ x, S x ∧ R x b
def Match (R : A → B → Prop) (D : A → Prop) (f : A → B) :=
 (∀ x,D x → R x (f x)) ∧ OneOne D f

-- Bad S: all usable slots can be packed into S while leaving out a member.
def Deficit (R : A → B → Prop) (D : A → Prop) :=
 ∃ S : A → Prop, (∀ x, S x → D x) ∧ ∃ p, S p ∧ ∃ g : B → A,
   (∀ b, Near R S b → S (g b) ∧ g b ≠ p) ∧ OneOne (Near R S) g

theorem shortage {R : A → B → Prop} {D : A → Prop}
 (l : list A) (cov : ∀ x,D x → x ∈ l) (bad : Deficit R D) :
 ¬ ∃ f, Match R D f :=
begin
 cases bad with S h, cases h with sub h, cases h with p h, cases h with sp h,
 cases h with g h, intro result, cases result with f m,
 have nb : ∀ x,S x → Near R S (f x) := λ x sx, ⟨x,sx,m.1 x (sub x sx)⟩,
 have surj := finite_onto l S (λ x sx,cov x (sub x sx)),
 cases surj (λ x,g (f x)) (λ x sx,(h.1 _ (nb x sx)).1)
   (λ x sx y sy e,m.2 x (sub x sx) y (sub y sy)
     (h.2 _ (nb x sx) _ (nb y sy) e)) p sp with x hx,
 exact (h.1 _ (nb x hx.1)).2 hx.2
end


def Except (D : A → Prop) (p : A) := λ x, D x ∧ x ≠ p
def Used (D : A → Prop) (f : A → B) (b : B) := ∃ x, D x ∧ f x = b
def CanLeave (R : A → B → Prop) (D : A → Prop) (p : A) (f : A → B)
 (T : A → Prop) (x : A) :=
 ∃ g : A → B, Match R (Except D x) g ∧
   (∀ z, Except D x z → Used (Except D p) f (g z)) ∧ (∀ z, ¬ T z → g z = f z)
-- A cluster of claimants. Each member can be left unassigned by rearranging
-- only this cluster and using only the originally occupied slots.
def Cluster (R : A → B → Prop) (D : A → Prop) (p : A) (f : A → B) (T : A → Prop) :=
 ∀ x, T x → D x ∧ CanLeave R D p f T x
def Reach (R : A → B → Prop) (D : A → Prop) (p : A) (f : A → B) (x : A) :=
 ∃ T, Cluster R D p f T ∧ T x

variables {R : A → B → Prop} {D : A → Prop} {p : A} {f : A → B}
theorem seed (dp : D p) (m : Match R (Except D p) f) : Reach R D p f p :=
begin
 refine ⟨λ x,x = p, _,rfl⟩, intros x e, change x = p at e, subst x,
 exact ⟨dp,f,m,λ z dz,⟨z,dz,rfl⟩,λ _ _, rfl⟩
end

-- Insert an edge. The new domain may also drop the previous owner of b.
theorem assign {E : A → Prop} {x : A} {b : B} {g : A → B}
 (m : Match R (Except D x) g) (sub : ∀ z,E z → D z)
 (ok : R x b) (free : ∀ z, E z → z ≠ x → g z ≠ b) :
 Match R E (λ z, if z = x then b else g z) :=
begin
 split,
 { intros z ez, dsimp, by_cases e : z = x,
   { rw [if_pos e,e], exact ok },
   { rw [if_neg e], exact m.1 z ⟨sub z ez,e⟩ } },
 { intros z ez w ew e, dsimp at e, by_cases zx : z = x,
   { rw [if_pos zx] at e, by_cases wx : w = x,
     { exact zx.trans wx.symm },
     { rw [if_neg wx] at e, exact absurd e.symm (free w ew wx) } },
   { rw [if_neg zx] at e, by_cases wx : w = x,
     { rw [if_pos wx] at e, exact absurd e (free z ez zx) },
     { rw [if_neg wx] at e, exact m.2 z ⟨sub z ez,zx⟩ w ⟨sub w ew,wx⟩ e } } }
end

-- If no enlargement exists, every neighbour of a reachable claimant is occupied.
theorem blocked (no : ¬ ∃ g, Match R D g)
 {b : B} (n : Near R (Reach R D p f) b) : Used (Except D p) f b :=
begin
 cases n with x nx, cases nx with rx ok, cases rx with T h,
 cases (h.1 x h.2).2 with g mg,
 apply classical.by_contradiction, intro nb, apply no,
 refine ⟨λ z, if z = x then b else g z, assign mg.1 (λ z dz,dz) ok _⟩,
 intros z dz ne e, apply nb, rw [← e], exact mg.2.1 z ⟨dz,ne⟩
end

-- Alternating-path step, with no appeal to the existence of a shortest path.
theorem reach_owner {y : A} (dy : Except D p y)
 (n : Near R (Reach R D p f) (f y)) : Reach R D p f y :=
begin
 cases n with x nx, cases nx with rx ok, cases rx with T h, cases h with cls tx,
 by_cases ty : T y,
 { exact ⟨T,cls,ty⟩ },
 let U : A → Prop := λ z,T z ∨ z=y,
 refine ⟨U,_,or.inr rfl⟩, intros w uw,
 cases uw with tw wy,
 { cases cls w tw with dw cw, cases cw with g mg,
   exact ⟨dw,g,mg.1,mg.2.1,λ z nz,mg.2.2 z (λ tz,nz (or.inl tz))⟩ },
 subst w, cases (cls x tx).2 with g mg,
 have yx : y ≠ x := λ e,ty (e.symm ▸ tx),
 have gy := mg.2.2 y ty,
 refine ⟨dy.1,λ z,if z=x then f y else g z,
   assign mg.1 (λ z dz,dz.1) ok _,_,_⟩,
 { intros z dz zx e, exact dz.2 (mg.1.2 z ⟨dz.1,zx⟩ y ⟨dy.1,yx⟩ (e.trans gy.symm)) },
 { intros z dz, by_cases zx : z = x,
   { rw [if_pos zx], exact ⟨y,dy,rfl⟩ },
   { rw [if_neg zx], exact mg.2.1 z ⟨dz.1,zx⟩ } },
 { intros z nz,
   have nt : ¬ T z := λ tz,nz (or.inl tz),
   have zx : z ≠ x := λ e, nt (e.symm ▸ tx),
   rw [if_neg zx], exact mg.2.2 z nt }
end

theorem extend (dp : D p) (m : Match R (Except D p) f)
 (enough : ¬ Deficit R D) : ∃ g, Match R D g :=
begin
 apply classical.by_contradiction, intro no, apply enough,
 let S := Reach R D p f,
 have sub : ∀ x,S x → D x,
 { intros x rx, cases rx with T h, exact (h.1 x h.2).1 },
 have owned : ∀ b,∃ y, Near R S b → Except D p y ∧ f y=b,
 { intro b, by_cases n : Near R S b,
   { cases blocked no n with y hy, exact ⟨y,λ _,hy⟩ },
   { exact ⟨p,λ nb,absurd nb n⟩ } },
 let c : B → A := λ b,classical.some (owned b),
 have hc : ∀ b,Near R S b → Except D p (c b) ∧ f (c b)=b :=
    λ b,classical.some_spec (owned b),
 refine ⟨S,sub,p,seed dp m,c,_,_⟩,
 { intros b n, have v := hc b n, refine ⟨reach_owner v.1 _,v.1.2⟩,
   rw [v.2], exact n },
 { intros b nb a na e, exact (hc b nb).2.symm.trans ((congr_arg f e).trans (hc a na).2) }
end

theorem no_shortage (l : list A) (b : B) (R : A → B → Prop)
 (D : A → Prop) (cov : ∀ x,D x → x ∈ l) (enough : ¬ Deficit R D) :
 ∃ g, Match R D g :=
begin
 induction l with p l ih generalizing D,
 { have h : ∀ x,D x → false := λ x dx,list.not_mem_nil x (cov x dx),
   exact ⟨λ _,b,λ x dx,false.elim (h x dx),λ x dx,false.elim (h x dx)⟩ },
 { have small : ¬ Deficit R (Except D p),
   { intro v, cases v with S hs, exact enough ⟨S,λ x sx,(hs.1 x sx).1,hs.2⟩ },
   cases ih (Except D p) (λ x dx, or.resolve_left
      ((list.mem_cons_iff _ _ _).mp (cov x dx.1)) dx.2) small with g m,
   by_cases dp : D p,
   { exact extend dp m enough },
   { have e : ∀ x,D x → Except D p x := λ x dx,⟨dx,λ eq,dp (eq ▸ dx)⟩,
     exact ⟨g,λ x dx,m.1 x (e x dx),λ x dx y dy,m.2 x (e x dx) y (e y dy)⟩ } }
end

-- The dummy element b is used only to totalize functions outside D.
theorem hall (l : list A) (b : B) (R : A → B → Prop)
 (D : A → Prop) (cov : ∀ x,D x → x ∈ l) :
 (∃ g, Match R D g) ↔ ¬ Deficit R D :=
⟨λ m d,shortage l cov d m,no_shortage l b R D cov⟩

-- Everyone can use the single slot. No simultaneous grant exists.
theorem single_slot : (∀ x : bool, ∃ y : unit, true) ∧
 ¬ ∃ f, Match (λ (_ : bool) (_ : unit),true) (λ _,true) f :=
begin
 split, {exact λ _,⟨(),trivial⟩}, intro v, cases v with f h,
 have e : f tt = f ff, { cases f tt, cases f ff, refl },
 exact bool.no_confusion (h.2 tt trivial ff trivial e)
end
end Slots

/- M6-M7. Each claimant may be a household or a committee with many members.
   A grant is irrevocable and based on a publicly specified observation only.
   This section applies the Hall criterion just proved; it does not assert that
   all institutional choices are matchings. -/
namespace Public
open Slots
universes u v w t q
variables {A : Type u} {B : Type v} {W : Type w} {O : Type t} {I : Type q}
def Common (e : W → O) (r : W → A → B → Prop) (o : O) (x : A) (b : B) :=
 ∀ w,e w = o → r w x b
def Guarantee (e : W → O) (r : W → A → B → Prop) (D : A → Prop) :=
 ∃ rule : O → A → B,∀ w, Match (r w) D (rule (e w))
def SafePlans (e : W → O) (r : W → A → B → Prop) (D : A → Prop) :=
 ∀ w, ∃ f, Match (Common e r (e w)) D f

theorem common_plan (e : W → O) (r : W → A → B → Prop) (D : A → Prop)
 (defaultSlot : B) : Guarantee e r D ↔ SafePlans e r D :=
begin
 split,
 { intro h, cases h with rule g, intro w,
   refine ⟨rule (e w),_,(g w).2⟩,
   intros x dx z eq, rw [← eq], exact (g z).1 x dx },
 { intro h, have avail : ∀ o,∃ f, (∃ w,e w=o) → Match (Common e r o) D f,
   { intro o, cases classical.em (∃ w,e w=o) with yes no,
     { cases yes with w hw, subst o, cases h w with f m, exact ⟨f,λ _,m⟩ },
     { exact ⟨λ _,defaultSlot,λ y,absurd y no⟩ } },
   refine ⟨λ o,classical.some (avail o),_⟩, intro w,
   have g := classical.some_spec (avail (e w)) ⟨w,rfl⟩,
   exact ⟨λ x dx,g.1 x dx w rfl,g.2⟩ }
end

theorem public_hall (l : list A) (b : B) (D : A → Prop) (cov : ∀ x,D x → x ∈ l)
 (e : W → O) (r : W → A → B → Prop) :
 Guarantee e r D ↔ ∀ w, ¬ Deficit (Common e r (e w)) D :=
begin
 rw [common_plan e r D b], split,
 { intros h w, exact (hall l b _ D cov).mp (h w) },
 { intros h w, exact (hall l b _ D cov).mpr (h w) }
end

-- A time slot is usable by a body only if each required member can participate.
def AllCan (member : A → I → Prop) (free : W → I → B → Prop)
 (w : W) (a : A) (b : B) := ∀ i, member a i → free w i b

theorem group_intersection (e : W → O) (member : A → I → Prop)
 (free : W → I → B → Prop) (o : O) (a : A) (b : B) :
 Common e (AllCan member free) o a b ↔
 (∀ i, member a i → Common e free o i b) :=
⟨λ h i m w eq,h w eq i m,λ h w eq i m,h i m w eq⟩

theorem refine_record {e : W → O} {j : W → I} {r : W → A → B → Prop}
 {D : A → Prop} (forget : I → O) (coarse : ∀ w,forget (j w)=e w)
 (g : Guarantee e r D) : Guarantee j r D :=
begin
 cases g with rule ok, refine ⟨λ i,rule (forget i),_⟩, intro w,
 rw [coarse], exact ok w
end

theorem extra_options {e : W → O} {r s : W → A → B → Prop}
 {D : A → Prop} (more : ∀ w a b,r w a b → s w a b)
 (g : Guarantee e r D) : Guarantee e s D :=
begin
 cases g with rule ok, exact ⟨rule,λ w,⟨λ x dx,more w x _ ((ok w).1 x dx),(ok w).2⟩⟩
end

def swapPlan : bool → bool → bool
| ff x := x
| tt x := bnot x
def swapEdge (w x b : bool) := b = swapPlan w x

theorem full_record : Guarantee id swapEdge (λ _,true) :=
begin
 refine ⟨swapPlan,_⟩, intro w, refine ⟨λ x dx,rfl,_⟩,
 intros x tx y ty h, change swapPlan w x = swapPlan w y at h,
 cases w; cases x; cases y; try {refl}; cases h
end
theorem lost_record : ¬ Guarantee (λ (_ : bool),()) swapEdge (λ _,true) :=
begin
 intro g, cases g with rule ok,
 have a : rule () ff = ff := (ok ff).1 ff trivial,
 have b : rule () ff = tt := (ok tt).1 ff trivial,
 exact bool.no_confusion (a.symm.trans b)
end

-- A second applicant may be restricted to either one of the two slots.
-- The first person accepts either slot. The second decision can see the world.
def Complete (w first second : bool) := second = w ∧ first ≠ second
theorem hindsight : ∀ w, ∃ a b,Complete w a b :=
begin intro w, refine ⟨bnot w,w,rfl,_⟩, cases w; exact dec_trivial end
theorem irrevocable : ¬ ∃ a,∀ w, ∃ b,Complete w a b :=
begin
 intro h, cases h with a ha, cases ha a with b hb, exact hb.2 hb.1.symm
end
theorem staging : ∃ a,∀ w,∃ a' b,Complete w a' b ∧ (a'=a ∨ a=w) :=
begin
 refine ⟨ff,_⟩,intro w, cases w,
 {exact ⟨tt,ff,⟨rfl,dec_trivial⟩,or.inr rfl⟩},
 {exact ⟨ff,tt,⟨rfl,dec_trivial⟩,or.inl rfl⟩}
end
end Public

/- M7. §§ 301–319 as a point of comparison, not attribution.
   A two-person profile from Sen's liberal paradox (1970).
   a = the first reads, b = the second reads, z = neither reads.
   Smaller ranks are preferred. Each person controls a distinct pair. -/
namespace Choice
inductive Outcome | a | b | z
open Outcome
def firstRank : Outcome → ℕ
| z := 0
| a := 1
| b := 2
def secondRank : Outcome → ℕ
| a := 0
| b := 1
| z := 2
def Strict (r : Outcome → Outcome → Prop) :=
 (∀ x,¬ r x x) ∧ (∀ x y z,r x y → r y z → r x z)
def Pareto (r : Outcome → Outcome → Prop) :=
 ∀ x y, firstRank x < firstRank y → secondRank x < secondRank y → r x y
def OwnPairs (r : Outcome → Outcome → Prop) := r z a ∧ r b z

theorem rank_order (u : Outcome → ℕ) : Strict (λ x y,u x < u y) :=
⟨λ _,nat.lt_irrefl _,λ x y z,nat.lt_trans⟩

theorem profile : firstRank z < firstRank a ∧ secondRank b < secondRank z ∧
 firstRank a < firstRank b ∧ secondRank a < secondRank b :=
by {unfold firstRank secondRank, exact dec_trivial}

theorem impossible (r : Outcome → Outcome → Prop) (s : Strict r) (p : Pareto r)
 (own : OwnPairs r) : false :=
begin
 have ab := p a b profile.2.2.1 profile.2.2.2,
 exact s.1 a (s.2 a b a ab (s.2 b z a own.2 own.1))
end

theorem drop_second :
 ∃ r,Strict r ∧ Pareto r ∧ r z a ∧ ¬ r b z :=
⟨_,rank_order firstRank,λ x y h _,h,profile.1,
 show ¬ (firstRank b < firstRank z),from nat.not_lt_zero _⟩

theorem drop_first :
 ∃ r,Strict r ∧ Pareto r ∧ r b z ∧ ¬ r z a :=
⟨_,rank_order secondRank,λ x y _ h,h,profile.2.1,
 show ¬ (secondRank z < secondRank a),from nat.not_lt_zero _⟩

def privateRank : Outcome → ℕ
| b := 0
| z := 1
| a := 2
theorem drop_pareto : ∃ r,Strict r ∧ OwnPairs r ∧ ¬ Pareto r :=
begin
 refine ⟨_,rank_order privateRank,_,_⟩,
 { change 1 < (2:ℕ) ∧ 0 < (1:ℕ),exact dec_trivial },
 { intro p,exact nat.not_lt_zero _ (p a b profile.2.2.1 profile.2.2.2) }
end
end Choice

/- M7. A route, a faithful channel, and power over the agenda differ.
   A reported proposition travels through contexts that can identify
   different inputs. -/
namespace Voice
universes u v w
variables {A : Type u} {B : Type v} {C : Type w}
def Preserves (f : A → B) := ∀ x y, f x = f y → x=y
def Recover (f : A → B) := ∃ g : B → A,∀ x,g (f x)=x
theorem preserve (f : A → B) (g : B → C) (hf : Preserves f) (hg : Preserves g) :
 Preserves (λ x,g (f x)) := λ x y e,hf _ _ (hg _ _ e)
theorem loss (f : A → B) (g : B → C) (h : ¬ Preserves f) :
 ¬ Preserves (λ x,g (f x)) := by {intro p, apply h, intros x y e, apply p, change g (f x) = g (f y), rw [e]}
theorem restore (f : A → B) (h : Recover f) : Preserves f :=
begin
 cases h with g good, intros x y eq,
 exact (good x).symm.trans ((congr_arg g eq).trans (good y))
end

def CanChange (f : A → B) := ∃ x y,f x ≠ f y
theorem archive_gap : ∃ record : bool → bool,∃ decide : bool → bool,
 Recover record ∧ CanChange record ∧ ¬ CanChange (λ x,decide (record x)) :=
begin
 refine ⟨id,λ _,ff,⟨id,λ _,rfl⟩,⟨ff,tt,λ e,bool.no_confusion e⟩,_⟩,
 intro w,cases w with x hx,cases hx with y ne,exact ne rfl
end

-- An issue can have different feasible decisions in otherwise
-- indistinguishable situations. Existence of a robust selector is not
-- the same property as recoverability of every detail.
def Acts (e : A → B) (ok : A → C → Prop) :=
 ∃ g : B → C,∀ x,ok x (g (e x))
theorem robust (e : A → B) (ok : A → C → Prop) :
 Acts e ok ↔ ∀ y,∃ c,∀ x,e x=y → ok x c :=
begin
 split,
 { intro a,cases a with g h,intro y,refine ⟨g y,_⟩,intros x eq,rw [← eq],exact h x },
 {intro h,exact ⟨λ y,classical.some (h y),λ x,classical.some_spec (h _) x rfl⟩}
end

-- For an empty observable cell the theorem still asks for a default action.
theorem simple_works :
 Acts (λ (_ : bool),()) (λ x y : bool,x=y ∨ y=tt) ∧ ¬ Preserves (λ (_ : bool),()) :=
⟨⟨λ _,tt,λ _,or.inr rfl⟩,λ h,bool.no_confusion (h tt ff rfl)⟩
-- No unanimous time even though each pair has one. Same phenomenon for
-- an agenda rule that requires one instruction common to all observations.
theorem pairs_fail :
 (∀ x y : Assembly.Shift, ∃ t,Assembly.broken x t ∧ Assembly.broken y t) ∧
 ¬ Acts (λ (_ : Assembly.Shift),()) Assembly.broken :=
begin
 refine ⟨Assembly.fragmented.1,_⟩,intro h,cases h with rule h,
 exact Assembly.fragmented.2 ⟨rule (),λ x,h x⟩
end

-- Recording an extra bit *can* repair a missing response, but that
-- does not imply that collecting more data is always justified.
theorem distinguish : Acts (id : bool → bool) (λ x y,x=y) ∧
 ¬ Acts (λ (_ : bool),()) (λ x y,x=y) :=
begin
 refine ⟨⟨id,λ _,rfl⟩,_⟩, intro g, cases g with f h,
 exact bool.no_confusion ((h tt).trans (h ff).symm)
end
end Voice

/- M8. §§ 209, 257–260, 321–360. Distinguish persons, communities
   and histories. No historical causality is inferred by this formal file. -/
namespace History
universes u v w
variables {A : Type u} {B : Type v} {S : Type w}
def Inc (p q : A → Prop) := ∀ a,p a → q a
def Growth (H : ℕ → A → Prop) := ∀ n,Inc (H n) (H (n+1))
def Full (H : ℕ → A → Prop) := ∀ x,∃ n,H n x
def Achieve (H : ℕ → A → Prop) := ∃ n,∀ x,H n x
theorem accumulate (H : ℕ → A → Prop) (g : Growth H) (n m : ℕ) (le : n ≤ m) :
 Inc (H n) (H m) :=
begin
 induction le with k h ih,
 {exact λ x h,h}, {exact λ x hx,g k x (ih x hx)}
end
theorem local_only : ∃ H : ℕ → bool → Prop,Growth H ∧ ¬ Full H :=
begin
 refine ⟨λ n x,x=tt,λ _ _ p,p,_⟩,intro f,cases f ff with n h,exact bool.no_confusion h
end
theorem open_horizon : ∃ H : ℕ → ℕ → Prop,Growth H ∧ Full H ∧ ¬ Achieve H :=
begin
 refine ⟨λ n x,x ≤ n,λ n x p,nat.le_succ_of_le p,λ x,⟨x,nat.le_refl x⟩,_⟩,
 intro h,cases h with n hn,exact nat.lt_irrefl n (hn (n+1))
end
theorem finite_arrival (l : list A) (H : ℕ → A → Prop) (g : Growth H) (f : Full H) :
 ∃ n,∀ x,x ∈ l → H n x :=
begin
 induction l with x l ih,
 {exact ⟨0,λ i hi,absurd hi (list.not_mem_nil i)⟩},
 cases f x with m hm,cases ih with n hn,
 have both : ∃ k,m ≤ k ∧ n ≤ k,
 {cases @nat.le_total m n with h h,
   {exact ⟨n,h,nat.le_refl _⟩},{exact ⟨m,nat.le_refl _,h⟩}},
 cases both with k hk, refine ⟨k,_⟩,intros a ha,
 cases (list.mem_cons_iff _ _ _).mp ha with e tail,
 {subst a,exact accumulate H g m k hk.1 x hm},
 {exact accumulate H g n k hk.2 a (hn a tail)}
end

theorem fixed_population (l : list A) (H : ℕ → A → Prop) (cov : ∀ x,x ∈ l)
 (g : Growth H) (f : Full H) : Achieve H :=
begin
 cases finite_arrival l H g f with n hn,exact ⟨n,λ x,hn x (cov x)⟩
end
theorem incomparable :
 ∃ p q : bool → Prop,¬ Inc p q ∧ ¬ Inc q p :=
⟨λ x,x=tt,λ y,y=ff,λ h,bool.no_confusion (h tt rfl),λ h,bool.no_confusion (h ff rfl)⟩

-- On every finite initial segment two unbounded continuations can agree.
theorem undecided (h : ℕ → Prop) (k : ℕ) :
 ∃ p q : ℕ → Prop,(∀ n,n ≤ k → ((p n ↔ h n) ∧ (q n ↔ h n))) ∧
 (∀ n,k < n → p n) ∧ (∀ n,k < n → ¬ q n) :=
begin
 refine ⟨λ n,h n ∨ k<n,λ n,h n ∧ n ≤ k,_,λ n b,or.inr b,_⟩,
 { intros n b, exact ⟨⟨λ v,or.elim v id (λ bad,absurd (nat.lt_of_lt_of_le bad b) (nat.lt_irrefl k)),or.inl⟩,
   ⟨and.left,λ v,⟨v,b⟩⟩⟩ },
 { intros n a b,exact nat.lt_irrefl k (nat.lt_of_lt_of_le a b.2) }
end

-- Equality of persons and inequality of standing among polities can
-- coexist in distinct sorts. Deriving a clash needs an additional bridge.
def Bridge (member : A → B → Prop) (respect : A → Prop) (equal : B → Prop) :=
 ∀ g,(∃ x,member x g) → (∀ x,member x g → respect x) → equal g

theorem crossing (member : A → B → Prop) (respect : A → Prop) (equal : B → Prop)
 (people : ∀ a,respect a) (seen : ∀ g,∃ a,member a g)
 (link : Bridge member respect equal) : ∀ g,equal g :=
λ g,link g (seen g) (λ a _,people a)

theorem sorts :
 ∃ member : bool → bool → Prop,∃ respect equal : bool → Prop,
 (∀ a,respect a) ∧ (∀ g,∃ a,member a g) ∧ equal tt ∧ ¬ equal ff ∧
 ¬ Bridge member respect equal :=
begin
 refine ⟨λ a g,a=g,λ _,true,λ g,g=tt,λ _,trivial,λ g,⟨g,rfl⟩,
   rfl,λ e,bool.no_confusion e,_⟩,
 intro b,exact bool.no_confusion (b ff ⟨ff,rfl⟩ (λ a _,trivial))
end

-- A terminal institutional signature can forget the cost of its path.
theorem survivors : ∃ h k : bool → bool → Prop, (∀ a,h tt a ↔ k tt a) ∧
 (∀ t a,h t a) ∧ ¬ (∀ t a,k t a) :=
begin
 refine ⟨λ _ _,true,λ t a,t=tt ∨ a=tt,λ a,⟨λ _,or.inl rfl,λ _,trivial⟩,
   λ _ _,trivial,_⟩,intro v,cases v ff ff with e e;exact bool.no_confusion e
end
end History

/- Original institutional application. A right to put a challenge on the
   agenda has a time cost, a visibility condition and a continuation test.
   X is a public constitutional state. A is a list of claimant bodies.
   A seat means one non-shareable appointment/translation slot, not a vote.
   W denotes conditions within a round, O a signal observed before assignment.
   The state-transition relation is given separately. -/
namespace Renew
open Slots Public Supply
universes u v w z t
variables {X : Type u} {A : Type v} {B : Type w} {W : Type z} {O : Type t}

def Here (D : A → Prop) (e : X → W → O) (r : X → W → A → B → Prop)
 (s : X) (g : O → A → B) := ∀ w,Match (r s w) D (g (e s w))

def Protected (D : A → Prop) (e : X → W → O) (r : X → W → A → B → Prop)
 (next : X → (O → A → B) → X → Prop) (K : X → Prop) :=
 ∀ s,K s → ∃ g,Here D e r s g ∧ ∀ t,next s g t → K t

def Keep (D : A → Prop) (e : X → W → O) (r : X → W → A → B → Prop)
 (next : X → (O → A → B) → X → Prop) (s : X) :=
 ∃ K : X → Prop,K s ∧ Protected D e r next K

-- A single public policy has to work at every reachable public state.
def ViablePolicy (D : A → Prop) (e : X → W → O) (r : X → W → A → B → Prop)
 (next : X → (O → A → B) → X → Prop) (s : X) :=
 ∃ policy : X → O → A → B, ∀ t, Path (λ x y,next x (policy x) y) s t →
 Here D e r t (policy t)

variables {D : A → Prop} {e : X → W → O} {r : X → W → A → B → Prop}
 {next : X → (O → A → B) → X → Prop}

theorem largest : Protected D e r next (Keep D e r next) :=
begin
 intros s h,cases h with K hK,cases hK.2 s hK.1 with g hg,
 exact ⟨g,hg.1,λ t y,⟨K,hg.2 t y,hK.2⟩⟩
end

theorem policy_iff (b : B) (s : X) :
 Keep D e r next s ↔ ViablePolicy D e r next s :=
begin
 split,
 { intro k, cases k with K hk,
   have pick : ∀ x,∃ g,K x → Here D e r x g ∧ ∀ y,next x g y → K y,
   { intro x,cases classical.em (K x) with yes no,
     {cases hk.2 x yes with g hg,exact ⟨g,λ _,hg⟩},
     {exact ⟨λ _ _,b,λ h,absurd h no⟩} },
   let p : X → O → A → B := λ x,classical.some (pick x),
   have good : ∀ x,K x → Here D e r x (p x) ∧ ∀ y,next x (p x) y → K y :=
     λ x,classical.some_spec (pick x),
   have keep : ∀ x,K x → Operate (λ x y,next x (p x) y) K K x :=
     λ x a,⟨a,(good x a).2⟩,
   exact ⟨p,λ t path,(good t (propagate keep path hk.1)).1⟩ },
 { intro v,cases v with p hp,
   refine ⟨Path (λ x y,next x (p x) y) s, Path.here s,_⟩,
   intros x path,exact ⟨p x,hp x path,λ t w,append path (Path.next w (Path.here t))⟩ }
end

-- If transitions are independent of the chosen rule, reachability can
-- be computed before the matching problem. Each reachable state has
-- a Hall test in each *attainable* signal class.
theorem renewed_hall (l : list A) (b : B) (cov : ∀ x,D x → x ∈ l)
 (e : X → W → O) (r : X → W → A → B → Prop) (change : X → X → Prop) (s : X) :
 Keep D e r (λ x _ y,change x y) s ↔
 (∀ y,Path change s y → ∀ w, ¬ Deficit (Common (e y) (r y) (e y w)) D) :=
begin
 split,
 { intro h, cases (policy_iff b s).mp h with p hp,
   intros y route,exact (public_hall l b D cov (e y) (r y)).mp ⟨p y,hp y route⟩ },
 { intro v, refine ⟨Path change s,Path.here s,_⟩,intros y route,
   cases (public_hall l b D cov (e y) (r y)).mpr (v y route) with g good,
   exact ⟨g,good,λ z yz,append route (Path.next yz (Path.here z))⟩ }
end

def all : unit → Prop := λ _,true
def silent : bool → unit → unit := λ _ _,()
def forum (s : bool) (_ _ : unit) (b : bool) := s=ff
def nextClosed (s : bool) (_ : unit → unit → bool) (t : bool) := t=tt
def nextByGrant (s : bool) (g : unit → unit → bool) (t : bool) := t=g () ()
theorem same_today :
 (∀ g, Here all silent forum ff g) ∧
 ¬ Keep all silent forum nextClosed ff ∧ Keep all silent forum nextByGrant ff :=
begin
 have good : ∀ g, Here all silent forum ff g,
 { intros g w, refine ⟨λ _ _,rfl,_⟩,intros x _ y _ _,cases x,cases y,refl },
 refine ⟨good,_,_⟩,
 { intro alive,cases alive with K h,cases h.2 ff h.1 with a ha,
   cases h.2 tt (ha.2 tt rfl) with b hb,exact bool.no_confusion ((hb.1 ()).1 () trivial) },
 { refine ⟨λ s,s=ff,rfl,_⟩,intros x hx,change x=ff at hx,subst x,
   exact ⟨λ _ _,ff,good _,λ t h,h⟩ }
end

-- When agendas affect transitions, treating all possible transitions as
-- adversarial is too strong. Both systems below expose the same union of edges.
def forget (s : bool) (_ : unit → unit → bool) (t : bool) :=
 ∃ g, nextByGrant s g t
theorem forget_cost : Keep all silent forum nextByGrant ff ∧
 ¬ Keep all silent forum forget ff :=
begin
 refine ⟨same_today.2.2,_⟩,intro alive,cases alive with K h,
 cases h.2 ff h.1 with a ha,cases h.2 tt (ha.2 tt ⟨λ _ _,tt,rfl⟩) with b hb,
 exact bool.no_confusion ((hb.1 ()).1 () trivial)
end

-- A rule that allows no successor passes a universal transition test
-- vacuously. "Keep" is a safety property, not liveness or fairness.
theorem terminal : Keep all silent forum (λ _ _ _,false) ff :=
begin
 refine ⟨λ x,x=ff,rfl,_⟩,intros x hx,change x=ff at hx,subst x,
 exact ⟨λ _ _,ff,same_today.1 _,λ t h,false.elim h⟩
end


-- Stronger local requirement. A genuine move must be possible and all
-- legal continuations must preserve the test.
def OpenKeep (D : A → Prop) (e : X → W → O) (r : X → W → A → B → Prop)
 (next : X → (O → A → B) → X → Prop) (s : X) :=
 ∃ K : X → Prop,K s ∧ ∀ x,K x → ∃ g,Here D e r x g ∧
   (∃ y,next x g y) ∧ ∀ y,next x g y → K y
theorem to_safety {s : X} (h : OpenKeep D e r next s) : Keep D e r next s :=
begin
 cases h with K hk,refine ⟨K,hk.1,_⟩,intros x hx,
 cases hk.2 x hx with g hg,exact ⟨g,hg.1,hg.2.2⟩
end
theorem exclude_terminal : ¬ OpenKeep all silent forum (λ _ _ _,false) ff :=
begin
 intro live,cases live with K hk,cases hk.2 ff hk.1 with g hg,
 cases hg.2.1 with y hy,exact hy
end
theorem repeatable : OpenKeep all silent forum nextByGrant ff :=
begin
 refine ⟨λ s,s=ff,rfl,_⟩,intros x hx,change x=ff at hx,subst x,
 exact ⟨λ _ _,ff,same_today.1 _,⟨ff,rfl⟩,λ t h,h⟩
end
-- No constraint that a constitutional change must be substantive: the
-- self-loop in repeatable is deliberate.
theorem open_hall (l : list A) (b : B) (cov : ∀ x,D x → x ∈ l)
 (e : X → W → O) (r : X → W → A → B → Prop) (change : X → X → Prop) (s : X) :
 OpenKeep D e r (λ x _ y,change x y) s ↔
 (∀ y,Path change s y → (∃ z,change y z) ∧
   ∀ w, ¬ Deficit (Common (e y) (r y) (e y w)) D) :=
begin
 split,
 { intro h, have good := (renewed_hall l b cov e r change s).mp (to_safety h),
   cases h with K hk,
   have step : ∀ x,K x → Operate change K K x,
   { intros x hx,cases hk.2 x hx with g hg,exact ⟨hx,hg.2.2⟩ },
   intros y py,cases hk.2 y (propagate step py hk.1) with g hg,
   exact ⟨hg.2.1,good y py⟩ },
 { intro v,refine ⟨Path change s,Path.here s,_⟩,intros y py,
   cases (public_hall l b D cov (e y) (r y)).mpr (v y py).2 with g hg,
   exact ⟨g,hg,(v y py).1,λ z yz,append py (Path.next yz (Path.here z))⟩ }
end
end Renew

/- §§ 279–281, 301–314. Editorial model of the end of deliberation.
   A protected coalition may force either answer by unanimity within it.
   The coalition family is a list of minimum guarantees, not necessarily
   the full set of winners. Voters can be an arbitrary type. -/
namespace Council
universe u
variables {A : Type u}
local attribute [instance] classical.prop_decidable
def Meets (K : (A → Prop) → Prop) :=
 ∀ c d,K c → K d → ∃ i,c i ∧ d i
def Honours (K : (A → Prop) → Prop) (f : (A → bool) → bool) :=
 ∀ c,K c → ∀ b : bool, ∀ v : A → bool,(∀ i,c i → v i=b) → f v=b
def Outside (v w : A → bool) (i : A) := ∀ j,j≠i → v j=w j
def Pivot (f : (A → bool) → bool) (i : A) :=
 ∃ v w, Outside v w i ∧ f v ≠ f w
def SoleOverlap (K : (A → Prop) → Prop) (i : A) :=
 ∃ c d, K c ∧ K d ∧ (∀ j,c j → d j → j=i)
def ForcedVoice (K : (A → Prop) → Prop) (i : A) :=
 ∀ f,Honours K f → Pivot f i

noncomputable def coalitionBallot (c : A → Prop) (j : A) : bool :=
 if c j then tt else ff
theorem must_meet (K : (A → Prop) → Prop) (f : (A → bool) → bool)
 (good : Honours K f) : Meets K :=
begin
 intros c d hc hd,apply classical.by_contradiction, intro disjoint,
 have yes : f (coalitionBallot c)=tt := good c hc tt (coalitionBallot c) (λ j h,if_pos h),
 have no : f (coalitionBallot c)=ff,
 { apply good d hd, intros j hj,unfold coalitionBallot,
   exact if_neg (λ h,disjoint ⟨j,h,hj⟩) },
 exact bool.no_confusion (yes.symm.trans no)
end

def Yes (K : (A → Prop) → Prop) (v : A → bool) :=
 ∃ c,K c ∧ ∀ j,c j → v j=tt
noncomputable def rule (K : (A → Prop) → Prop) (v : A → bool) : bool :=
 if Yes K v then tt else ff
theorem sufficient (K : (A → Prop) → Prop) (meet : Meets K) : Honours K (rule K) :=
begin
 intros c hc b v votes,unfold rule,cases b,
 { apply if_neg, intro h,cases h with d hd,cases meet c d hc hd.1 with j hj,
   exact bool.no_confusion ((votes j hj.1).symm.trans (hd.2 j hj.2)) },
 { exact if_pos ⟨c,hc,votes⟩ }
end
theorem decision_test (K : (A → Prop) → Prop) :
 (∃ f, Honours K f) ↔ Meets K :=
⟨λ h,exists.elim h (λ f hf,must_meet K f hf),λ h,⟨rule K,sufficient K h⟩⟩

-- Changing only i can reverse the result in every honouring rule.
theorem sole_gives_voice (K : (A → Prop) → Prop) (i : A)
 (h : SoleOverlap K i) : ForcedVoice K i :=
begin
 cases h with c h,cases h with d hd,
 intros f good,
 let v : A → bool := coalitionBallot c,
 let w : A → bool := λ j,if j=i then ff else v j,
 have yes : f v=tt := good c hd.1 tt v (λ j hj,if_pos hj),
 have no : f w=ff,
 { apply good d hd.2.1, intros j hj,
   change (if j=i then ff else coalitionBallot c j)=ff,
   cases classical.em (j=i) with e ne,
   {exact if_pos e},
   { rw [if_neg ne],unfold coalitionBallot,exact if_neg (λ k,ne (hd.2.2 j k hj)) } },
 exact ⟨v,w,λ j ne,(if_neg ne).symm,λ e,bool.no_confusion (yes.symm.trans (e.trans no))⟩
end

def Away (K : (A → Prop) → Prop) (i : A) (v : A → bool) :=
 ∃ c,K c ∧ ∀ j,c j → j≠i → v j=tt
noncomputable def ignoreOne (K : (A → Prop) → Prop) (i : A) (v : A → bool) : bool :=
 if Away K i v then tt else ff

theorem ignoreOne_voiceless (K : (A → Prop) → Prop) (i : A) : ¬ Pivot (ignoreOne K i) i :=
begin
 intro h,cases h with v h,cases h with w h,apply h.2,
 have same : Away K i v ↔ Away K i w,
 { split,
   { intro m,cases m with c hc,
     exact ⟨c,hc.1,λ j hj ne,(h.1 j ne).symm.trans (hc.2 j hj ne)⟩ },
   { intro m,cases m with c hc,
     exact ⟨c,hc.1,λ j hj ne,(h.1 j ne).trans (hc.2 j hj ne)⟩ } },
 unfold ignoreOne, cases classical.em (Away K i v) with y n,
 { rw [if_pos y,if_pos (same.mp y)] },
 { rw [if_neg n,if_neg (mt same.mpr n)] }
end
theorem ignoreOne_works (K : (A → Prop) → Prop) (i : A) (lack : ¬ SoleOverlap K i) :
 Honours K (ignoreOne K i) :=
begin
 intros c hc b v votes,unfold ignoreOne,cases b,
 { apply if_neg,intro h,cases h with d hd, apply lack,
   refine ⟨c,d,hc,hd.1,_⟩,intros j hj hk,
   apply classical.by_contradiction,intro ne,
   exact bool.no_confusion ((votes j hj).symm.trans (hd.2 j hk ne)) },
 { exact if_pos ⟨c,hc,λ j hj _,votes j hj⟩ }
end

-- Inconsistent promises make ForcedVoice vacuous. Always use the joint test.
theorem voice_test (K : (A → Prop) → Prop) (i : A) :
 ForcedVoice K i ↔ SoleOverlap K i :=
begin
 refine ⟨_,sole_gives_voice K i⟩,intro force,
 apply classical.by_contradiction,intro lack,
 exact ignoreOne_voiceless K i (force _ (ignoreOne_works K i lack))
end
def Guaranteed (K : (A → Prop) → Prop) (D : A → Prop) :=
 (∃ f,Honours K f) ∧ ∀ i,D i → ForcedVoice K i
theorem guarantee_test (K : (A → Prop) → Prop) (D : A → Prop) :
 Guaranteed K D ↔ Meets K ∧ ∀ i,D i → SoleOverlap K i :=
⟨λ h,⟨(decision_test K).mp h.1,λ i hi,(voice_test K i).mp (h.2 i hi)⟩,
 λ h,⟨(decision_test K).mpr h.1,λ i hi,(voice_test K i).mpr (h.2 i hi)⟩⟩
end Council

namespace Bench
open Council
inductive Seat | a | b | c
open Seat
def sides (u : Seat → Prop) :=
 (u a ∧ u b) ∨ (u a ∧ u c) ∨ (u b ∧ u c)
def verdict (v : Seat → bool) : bool :=
 if v a = v b then v a else v c
def Single (f : (Seat → bool) → bool) :=
 ∃ i, ∀ v, f v = v i

theorem honours_pairs : Honours sides verdict :=
begin
 intros u hu k v vote,unfold verdict,
 cases hu with ab other,
 { rw [vote a ab.1,vote b ab.2,if_pos rfl] },
 { cases other with ac bc,
   { rw [vote a ac.1,vote c ac.2],cases decidable.em (k=v b) with p n,
     {rw [if_pos p]}, {rw [if_neg n]} },
   { rw [vote b bc.1,vote c bc.2],cases decidable.em (v a=k) with p n,
     {rw [if_pos p,p]}, {rw [if_neg n]} } }
end

-- The power of a bloc does not produce a permanent individual ruler.
section
local attribute [instance] classical.prop_decidable
theorem no_single (f : (Seat → bool) → bool) (h : Honours sides f) :
 ¬ Single f :=
begin
 intro w,cases w with i lord,
 have vote : ∀ k : Seat, f (coalitionBallot (λ j,j≠k))=tt,
 { intro k,apply h (λ j,j≠k),
   { cases k,
     { exact or.inr (or.inr ⟨λ e,by cases e,λ e,by cases e⟩) },
     { exact or.inr (or.inl ⟨λ e,by cases e,λ e,by cases e⟩) },
     { exact or.inl ⟨λ e,by cases e,λ e,by cases e⟩ } },
   { intros j ne,unfold coalitionBallot,exact if_pos ne } },
 have e := vote i, rw [lord] at e,unfold coalitionBallot at e,
 have nn : ¬ i≠i := λ n,n rfl, rw [if_neg nn] at e,exact bool.no_confusion e
end

end

theorem every_seat (i : Seat) : SoleOverlap sides i :=
begin
 cases i,
 { refine ⟨λ j,j=a ∨ j=b,λ j,j=a ∨ j=c,
    or.inl ⟨or.inl rfl,or.inr rfl⟩,or.inr (or.inl ⟨or.inl rfl,or.inr rfl⟩),_⟩,
   intros j j1 j2,cases j1 with a1 b1,exact a1,cases j2 with a2 c2,exact a2,
   exact Seat.no_confusion (b1.symm.trans c2) },
 { refine ⟨λ j,j=a ∨ j=b,λ j,j=b ∨ j=c,
    or.inl ⟨or.inl rfl,or.inr rfl⟩,or.inr (or.inr ⟨or.inl rfl,or.inr rfl⟩),_⟩,
   intros j j1 j2,cases j1 with a1 b1,
   { cases j2 with b2 c2,exact b2,exact Seat.no_confusion (a1.symm.trans c2) },
   exact b1 },
 { refine ⟨λ j,j=a ∨ j=c,λ j,j=b ∨ j=c,
    or.inr (or.inl ⟨or.inl rfl,or.inr rfl⟩),or.inr (or.inr ⟨or.inl rfl,or.inr rfl⟩),_⟩,
   intros j j1 j2,cases j1 with a1 c1,
   { cases j2 with b2 c2,exact Seat.no_confusion (a1.symm.trans b2),exact c2 },
   exact c1 }
end

theorem unique_rule (f : (Seat → bool) → bool) (h : Honours sides f) :
 ∀ v, f v=verdict v :=
begin
 intro v, let k := verdict v,
 have enough : sides (λ j,v j=k),
 { change (v a=verdict v ∧ v b=verdict v) ∨ (v a=verdict v ∧ v c=verdict v) ∨
           (v b=verdict v ∧ v c=verdict v),
   unfold verdict,cases v a;cases v b;cases v c;exact dec_trivial },
 exact h _ enough k v (λ i vi,vi)
end

theorem one_result :
 (∀ v,∃! b,verdict v=b) ∧ ¬ Single verdict ∧ ∀ i, Pivot verdict i :=
⟨λ v,⟨_,rfl,λ b e,e.symm⟩,no_single _ honours_pairs,
 λ i,sole_gives_voice sides i (every_seat i) verdict honours_pairs⟩
end Bench

/- New application. Each appointment is a voting seat. An issue is binary;
   voters at all seats, including spare seats filled by regular members,
   can vary their ballots independently. A public record may conflate
   worlds: duties to honour coalitions are pooled by UNION, eligibility
   of a claimant for a seat by INTERSECTION. A protected seat can be
   pivotal in every decision rule compatible with that record. -/
namespace Hearing
open Slots Public Council Supply
universes u v w o z
variables {A : Type u} {B : Type v} {W : Type w} {O : Type o} {X : Type z}

def Pooled (e : W → O) (P : W → (B → Prop) → Prop) (s : O) (C : B → Prop) :=
 ∃ w,e w=s ∧ P w C
def Legal (e : W → O) (P : W → (B → Prop) → Prop) (s : O) (f : (B → bool) → bool) :=
 ∀ w,e w=s → Honours (P w) f
theorem pool (e : W → O) (P : W → (B → Prop) → Prop) (s : O) (f : (B → bool) → bool) :
 Legal e P s f ↔ Honours (Pooled e P s) f :=
begin
 split,
 { intros h C hc,cases hc with w hw,exact h w hw.1 C hw.2 },
 { intros h w eq C hc,exact h C ⟨w,eq,hc⟩ }
end

def Admits (D : A → Prop) (e : W → O) (r : W → A → B → Prop)
 (P : W → (B → Prop) → Prop) :=
 ∃ g : O → A → B,∀ w,
 (∃ f,Legal e P (e w) f) ∧ Match (r w) D (g (e w)) ∧
 ∀ f,Legal e P (e w) f → ∀ i,D i → Pivot f (g (e w) i)

def Eligible (e : W → O) (r : W → A → B → Prop) (P : W → (B → Prop) → Prop)
 (s : O) (i : A) (b : B) := Common e r s i b ∧ SoleOverlap (Pooled e P s) b

theorem local_test (l : list A) (b : B) (D : A → Prop) (cov : ∀ i,D i → i ∈ l)
 (e : W → O) (r : W → A → B → Prop) (P : W → (B → Prop) → Prop) :
 Admits D e r P ↔
 ∀ w,Meets (Pooled e P (e w)) ∧ ¬ Deficit (Eligible e r P (e w)) D :=
begin
 split,
 { intro h,cases h with g hg,intro w,
   cases (hg w).1 with f hf,
   refine ⟨must_meet _ _ ((pool e P (e w) f).mp hf),_⟩,
   apply (hall l b _ D cov).mp,
   refine ⟨g (e w),_,(hg w).2.1.2⟩,
   intros i hi,split,
   { intros v ev,rw [← ev],exact (hg v).2.1.1 i hi },
   { apply (voice_test _ _).mp,intros t ht,
     exact (hg w).2.2 t ((pool e P (e w) t).mpr ht) i hi } },
 { intro test,
   have choose : ∀ s, ∃ g, (∃ w,e w=s) → Match (Eligible e r P s) D g,
   { intro s,cases classical.em (∃ w,e w=s) with yes no,
     { cases yes with w hw,subst s,cases (hall l b _ D cov).mpr (test w).2 with g hg,
       exact ⟨g,λ _,hg⟩ },
     { exact ⟨λ _,b,λ u,absurd u no⟩ } },
   let g : O → A → B := λ s,classical.some (choose s),
   refine ⟨g,_⟩,intro w,
   have hg : Match (Eligible e r P (e w)) D (g (e w)) :=
    classical.some_spec (choose (e w)) ⟨w,rfl⟩,
   cases (decision_test _).mpr (test w).1 with f hf,
   refine ⟨⟨f,(pool _ _ _ _).mpr hf⟩,⟨λ i hi,(hg.1 i hi).1 w rfl,hg.2⟩,_⟩,
   intros j hj i hi,
   exact sole_gives_voice _ _ (hg.1 i hi).2 j ((pool e P (e w) j).mp hj) }
end

-- A separate public test at every state; exogenous transitions only.
def Again (D : A → Prop) (e : X → W → O) (r : X → W → A → B → Prop)
 (P : X → W → (B → Prop) → Prop) (change : X → X → Prop) (s : X) :=
 ∃ live : X → Prop,live s ∧ ∀ t,live t →
 Admits D (e t) (r t) (P t) ∧ (∃ y,change t y) ∧ ∀ y,change t y → live y

theorem repeated_test (l : list A) (b : B) (D : A → Prop) (cov : ∀ i,D i → i ∈ l)
 (e : X → W → O) (r : X → W → A → B → Prop)
 (P : X → W → (B → Prop) → Prop) (change : X → X → Prop) (s : X) :
 Again D e r P change s ↔ ∀ t,Path change s t → (∃ y,change t y) ∧
  ∀ w,Meets (Pooled (e t) (P t) (e t w)) ∧
      ¬ Deficit (Eligible (e t) (r t) (P t) (e t w)) D :=
begin
 split,
 { intro h,cases h with live hl,
   have closed : ∀ t,live t → Operate change live live t :=
     λ t a,⟨a,(hl.2 t a).2.2⟩,
   intros t path,have ok := hl.2 t (propagate closed path hl.1),
   exact ⟨ok.2.1,(local_test l b D cov _ _ _).mp ok.1⟩ },
 { intro h,refine ⟨Path change s,Path.here s,_⟩,
   intros t path,
   exact ⟨(local_test l b D cov _ _ _).mpr (h t path).2,(h t path).1,
    λ y hy,append path (Path.next hy (Path.here y))⟩ }
end
end Hearing

/- Counterexamples on disclosure.
   A policy designer can keep an old rule when the record is refined.
   A different question asks for power under EVERY lawful implementation. -/
namespace Records
open Council Hearing Slots
universes u v w p q
variables {A : Type u} {B : Type v} {W : Type w} {O : Type p} {I : Type q}
def Selectable (D : A → Prop) (e : W → O) (r : W → A → B → Prop)
 (P : W → (B → Prop) → Prop) :=
 ∃ g : O → A → B,∃ f : O → (B → bool) → bool,∀ w,
 Honours (P w) (f (e w)) ∧ Match (r w) D (g (e w)) ∧
 ∀ i,D i → Pivot (f (e w)) (g (e w) i)

theorem refine {e : W → O} {j : W → I} {r : W → A → B → Prop}
 {D : A → Prop} {P : W → (B → Prop) → Prop}
 (forget : I → O) (coarse : ∀ w,forget (j w)=e w)
 (g : Selectable D e r P) : Selectable D j r P :=
begin
 cases g with seats h,cases h with rule k,
 refine ⟨λ i,seats (forget i),λ i, rule (forget i),_⟩,
 intro w,rw [coarse],exact k w
end

theorem from_guarantee (D : A → Prop) (e : W → O) (r : W → A → B → Prop)
 (P : W → (B → Prop) → Prop) (h : Admits D e r P) : Selectable D e r P :=
begin
 cases h with g hg,
 have pick : ∀ o,∃ f, (∃ w,e w=o) → Legal e P o f,
 { intro o,cases classical.em (∃ w,e w=o) with v u,
   { cases v with w hw,subst o,cases (hg w).1 with f hf,exact ⟨f,λ _,hf⟩ },
   { exact ⟨λ _,ff,λ y,absurd y u⟩ } },
 let f := λ o,classical.some (pick o),
 refine ⟨g,f,_⟩,intro w,
 have ok : Legal e P (e w) (f (e w)) := classical.some_spec (pick (e w)) ⟨w,rfl⟩,
 exact ⟨ok w rfl,(hg w).2.1,(hg w).2.2 _ ok⟩
end

def alone : unit → Prop := λ _,true
def vague : bool → unit := λ _,()
def front (_ : bool) (_ : unit) (b : bool) := b=ff
def promise : bool → (bool → Prop) → Prop
| ff C := C ff
| tt C := C ff ∧ C tt

-- Under a shared procedural rule the first seat must count in both worlds.
theorem jointly : Admits alone vague front promise :=
begin
 refine ⟨λ _ _,ff,_⟩,intro w,
 refine ⟨⟨λ v,v ff,_⟩,⟨λ i h,rfl,_⟩,_⟩,
 { intros u _ C h v b a,cases u,
   { exact a ff h },{ exact a ff h.1 } },
 { intros i di j dj _,cases i,cases j,refl },
 { intros f hf i hi,
   have right : Honours (promise ff) f := hf ff rfl,
   exact sole_gives_voice (promise ff) ff
    ⟨λ j,j=ff,λ j,j=ff,rfl,rfl,λ j hj _,hj⟩ f right }
end

-- With different rules permitted, at state tt it is legal to count only
-- the second seat. The claimant, who can sit only in the first, loses a
-- guarantee, despite retaining the option of a responsive procedure.
theorem separately : ¬ Admits alone id front promise :=
begin
 intro h,cases h with g hg,
 have second : Legal id promise (id tt) (λ v,v tt),
 { intros u eq,change u=tt at eq,subst u,
   intros C h v ballot agree,exact agree tt h.2 },
 have k := (hg tt).2.2 _ second () trivial,
 have place : g (id tt) ()=ff := (hg tt).2.1.1 () trivial,
 rw [place] at k, cases k with v k,cases k with v' hk,
 exact hk.2 (hk.1 tt (λ e,bool.no_confusion e))
end

theorem leak :
 Selectable alone id front promise ∧ ¬ Admits alone id front promise :=
⟨refine vague (λ _,rfl) (from_guarantee _ _ _ _ jointly),separately⟩

def changeSeat (w : bool) (_ : unit) (b : bool) := b=w
def switched (w : bool) (C : bool → Prop) := C w
theorem separate_gain :
 Admits alone id changeSeat switched ∧ ¬ Admits alone vague changeSeat switched :=
begin
 split,
 { refine ⟨λ w _,w,_⟩,intro w,
   refine ⟨⟨λ v,v w,_⟩,⟨λ i h,rfl,_⟩,_⟩,
   { intros u eq,change u=w at eq,subst u, intros C h v ballot agree,exact agree w h },
   { intros i di j dj _,cases i,cases j,refl },
   { intros f hf i hi,
     exact sole_gives_voice (switched w) w
       ⟨λ j,j=w,λ j,j=w,rfl,rfl,λ j hj _,hj⟩ f (hf w rfl) } },
 { intro h,cases h with g hg,
   have a : g () ()=ff := (hg ff).2.1.1 () trivial,
   have b : g () ()=tt := (hg tt).2.1.1 () trivial,
   exact bool.no_confusion (a.symm.trans b) }
end
end Records
