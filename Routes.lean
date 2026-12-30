/- Timetables and decisions that have to leave the depot.
   Lean 3.42.1 core only. Works contains all service and capacity tests.
   Each world has one actual early report. The timetable may specify
   a different completion after the full world has been disclosed. -/
namespace Routes
universes u v w x y
variables {W : Type u} {P : Type v} {L : Type w} {E : Type x} {G : Type y}

def Handles (ok : W → P → Prop) (send : W → L) (reply : L → P) :=
 ∀ z, ok z (reply (send z))
def Covers (ok : W → P → Prop) (reply : L → P) :=
 ∀ z, ∃ i, ok z (reply i)

/- A reply table is fixed before the reporter sees a world. -/
theorem table (ok : W → P → Prop) (reply : L → P) :
 (∃ send, Handles ok send reply) ↔ Covers ok reply :=
begin
 split,
 { intro ex, cases ex with send h, exact λ z,⟨send z,h z⟩ },
 { intro h, exact ⟨λ z, classical.some (h z), λ z, classical.some_spec (h z)⟩ }
end

def Extends (ok : W → P → Prop) (first : P → E) (z : W) (e : E) :=
 ∃ p, ok z p ∧ first p = e
def Staged (ok : W → P → Prop) (first : P → E) (send : W → L)
 (start : L → E) (finish : W → P) :=
 ∀ z, ok z (finish z) ∧ first (finish z) = start (send z)

/- Early messages determine a prefix. All details are then disclosed. -/
theorem departure (ok : W → P → Prop) (first : P → E) (start : L → E) :
 (∃ send finish, Staged ok first send start finish) ↔
 Covers (Extends ok first) start :=
begin
 split,
 { intro ex, cases ex with send ex, cases ex with finish h,
   exact λ z, ⟨send z, finish z, h z⟩ },
 { intro h, cases (table (Extends ok first) start).2 h with send d,
   exact ⟨send, λ z, classical.some (d z), λ z, classical.some_spec (d z)⟩ }
end

/- A further shortening needs no larger early alphabet. -/
theorem postpone {A : Type y} (ok : W → P → Prop) (first : P → E)
 (send : W → L) (start : L → E) (finish : W → P) (g : E → A)
 (h : Staged ok first send start finish) :
 Staged ok (λ p, g (first p)) send (λ i, g (start i)) finish :=
 λ z, ⟨(h z).1,congr_arg g (h z).2⟩

def Open (uses : P → G → Prop) (closed : W → G → Prop) (z : W) (p : P) :=
 ∀ a, uses p a → ¬ closed z a
/- Within each report class a fixed route must avoid the union of
   all closures compatible with this report. Empty classes are allowed. -/
theorem fixed_report (uses : P → G → Prop) (closed : W → G → Prop)
 (send : W → L) (reply : L → P) :
 Handles (Open uses closed) send reply ↔
 ∀ i a, uses (reply i) a → ¬ ∃ z,send z = i ∧ closed z a :=
begin
 split,
 { intros h i a u ex, cases ex with z p,
   have r : uses (reply (send z)) a, { rw [p.1], exact u },
   exact h z a r p.2 },
 { intros h z a u c, exact h (send z) a u ⟨z,rfl,c⟩ }
end

def Independent (uses : P → G → Prop) := ∀ a, ∃ p, ¬ uses p a
def Control (uses : P → G → Prop) (boss : G → L) (p : P) (i : L) :=
 ∃ a, uses p a ∧ boss a = i
theorem unmerge (uses : P → G → Prop) (boss : G → L)
 (h : Independent (Control uses boss)) : Independent uses :=
begin
 intro a, cases h (boss a) with p u,
 exact ⟨p, λ v, u ⟨a,v,rfl⟩⟩
end
theorem rename (uses : P → G → Prop) (boss : G → L)
 (one : ∀ a b, boss a = boss b → a = b) (onto : ∀ i,∃ a, boss a = i)
 (h : Independent uses) : Independent (Control uses boss) :=
begin
 intro i, cases onto i with a q, cases h a with p u,
 refine ⟨p,_⟩, intro ex, cases ex with b r,
 exact u (one b a (r.2.trans q.symm) ▸ r.1)
end

/- In a full plan exactly one depot is omitted. When a depot is shut,
   the one to omit has to be that depot. -/
theorem separate (send : G → L) (skipped : L → G)
 (h : Handles (λ a b, b = a) send skipped) :
 ∀ a b, send a = send b → a = b :=
 λ a b e, (h a).symm.trans ((congr_arg skipped e).trans (h b))

inductive Bay
| east | north | west
open Bay
def Uses (skip a : Bay) := a ≠ skip

theorem no_disjoint : ∀ p q, ∃ a, Uses p a ∧ Uses q a :=
begin
 intros p q, cases p; cases q,
 { exact ⟨north,λ h,Bay.no_confusion h,λ h,Bay.no_confusion h⟩ },
 { exact ⟨west,λ h,Bay.no_confusion h,λ h,Bay.no_confusion h⟩ },
 { exact ⟨north,λ h,Bay.no_confusion h,λ h,Bay.no_confusion h⟩ },
 { exact ⟨west,λ h,Bay.no_confusion h,λ h,Bay.no_confusion h⟩ },
 { exact ⟨east,λ h,Bay.no_confusion h,λ h,Bay.no_confusion h⟩ },
 { exact ⟨east,λ h,Bay.no_confusion h,λ h,Bay.no_confusion h⟩ },
 { exact ⟨north,λ h,Bay.no_confusion h,λ h,Bay.no_confusion h⟩ },
 { exact ⟨east,λ h,Bay.no_confusion h,λ h,Bay.no_confusion h⟩ },
 { exact ⟨east,λ h,Bay.no_confusion h,λ h,Bay.no_confusion h⟩ }
end
theorem three_reports : Handles (λ a b : Bay, b = a) (λ a,a) (λ b,b) :=
 λ _,rfl
theorem not_two : ¬ ∃ send : Bay → bool, ∃ skipped : bool → Bay,
 Handles (λ a b, b = a) send skipped :=
begin
 intro ex, cases ex with s ex, cases ex with f h,
 have inj := separate s f h,
 have en : s east ≠ s north := λ e,Bay.no_confusion (inj _ _ e),
 have ew : s east ≠ s west := λ e,Bay.no_confusion (inj _ _ e),
 have nw : s north ≠ s west := λ e,Bay.no_confusion (inj _ _ e),
 cases a : s east; cases b : s north; cases c : s west;
 rw [a,b] at en; rw [a,c] at ew; rw [b,c] at nw,
 { exact en rfl },
 { exact en rfl },
 { exact ew rfl },
 { exact nw rfl },
 { exact nw rfl },
 { exact ew rfl },
 { exact en rfl },
 { exact en rfl }
end

/- A plan records the one bay to omit and the first bay visited. Both
   other bays are needed, hence the second visit is thereby determined. -/
def Valid (closed : Bay) (plan : Bay × Bay) :=
 plan.1 = closed ∧ Uses plan.1 plan.2
def early : Bay → bool
| east := tt
| _ := ff
def dispatch : bool → Bay
| tt := north
| ff := east

theorem two_early : Staged Valid prod.snd early dispatch
 (λ a, (a,dispatch (early a))) :=
begin
 intro a, refine ⟨⟨rfl,_⟩,rfl⟩, cases a; intro e; exact Bay.no_confusion e
end
theorem not_one_early : ¬ ∃ send : Bay → unit, ∃ start : unit → Bay,
 ∃ finish, Staged Valid prod.snd send start finish :=
begin
 intro ex, cases ex with send ex, cases ex with start ex, cases ex with finish h,
 let a := start (),
 have e : send a = (), { cases send a, refl },
 have t : (finish a).2 = a := (h a).2.trans (congr_arg start e),
 exact (h a).1.2 (t.trans (h a).1.1.symm)
end
/- Two previously independent bays receive the same veto holder. -/
def paired : Bay → Bay
| north := east
| other := other
theorem merger : Independent Uses ∧ ¬ Independent (Control Uses paired) :=
begin
 split,
 { intro a, exact ⟨a,λ n,n rfl⟩ },
 { intro mix, cases mix east with p h, cases p,
   { exact h ⟨north,λ e,Bay.no_confusion e,rfl⟩ },
   { exact h ⟨east,λ e,Bay.no_confusion e,rfl⟩ },
   { exact h ⟨east,λ e,Bay.no_confusion e,rfl⟩ } }
end
end Routes
