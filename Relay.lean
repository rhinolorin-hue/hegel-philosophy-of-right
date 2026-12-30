/- A decision is a set of admissible files X.  A positive requirement is red.
   White marks a compulsory refusal.  Rules are fixed before the filing.
   R is the direction of mandatory implications. E is an available amendment.
   Only E describes a trip that a person can make. Lean 3.42.1 core. -/
namespace Relay
universe u
variables {X : Type u}

inductive Walk (r : X → X → Prop) (a : X) : X → Prop
| stay : Walk a
| step {b c : X} : Walk b → r b c → Walk c

def Clash (red white : X → Prop) (r : X → X → Prop) :=
  ∃ a b, red a ∧ Walk r a b ∧ white b
def Least (red : X → Prop) (r : X → X → Prop) (b : X) :=
  ∃ a, red a ∧ Walk r a b
def Down (white : X → Prop) (r : X → X → Prop) (a : X) :=
  ∃ b, Walk r a b ∧ white b
def Closed (r : X → X → Prop) (f : X → Prop) :=
  ∀ a b, r a b → f a → f b
def Legal (red white : X → Prop) (r : X → X → Prop) (f : X → Prop) :=
  (∀ a, red a → f a) ∧ (∀ a, white a → ¬ f a) ∧ Closed r f
def Possible (red white : X → Prop) (r : X → X → Prop) :=
  ∃ f, Legal red white r f
def Mix (r e : X → X → Prop) (a b : X) := r a b ∨ e b a
def Win (e : X → X → Prop) (f : X → Prop) :=
  ∃ a b, e a b ∧ ¬ f a ∧ f b
def Each (red white : X → Prop) (r e : X → X → Prop) :=
  Possible red white r ∧ ∀ f, Legal red white r f → Win e f
def Fixed (red white : X → Prop) (r e : X → X → Prop) :=
  Possible red white r ∧ ∃ a b, e a b ∧
    ∀ f, Legal red white r f → ¬ f a ∧ f b

variables {red white f : X → Prop} {r e g : X → X → Prop}

/- Forward propagation along a finite sequence of implications. -/
theorem carry (h : Closed r f) {a b : X} (p : Walk r a b) (fa : f a) : f b :=
begin
  induction p with b c path edge ih,
  { exact fa },
  exact h b c edge ih
end

/- Both extremal rules are available. The second rejects exactly the vertices
   that are forced to reach white. -/
theorem extremal (h : ¬ Clash red white r) :
  Legal red white r (Least red r) ∧ Legal red white r (λ a, ¬ Down white r a) :=
begin
  split,
  { refine ⟨λ a x, ⟨a, x, Walk.stay⟩, _, _⟩,
    { intros b wb v, cases v with a ha,
      exact h ⟨a,b,ha.1,ha.2,wb⟩ },
    { intros a b edge v, cases v with c hc,
      exact ⟨c,hc.1,Walk.step hc.2 edge⟩ } },
  { refine ⟨_, λ b wb safe, safe ⟨b,Walk.stay,wb⟩, _⟩,
    { intros a ra v, cases v with b hb,
      exact h ⟨a,b,ra,hb.1,hb.2⟩ },
    { intros a b edge safe v, cases v with c hc,
      have step : Walk r a b := Walk.step Walk.stay edge,
      have p : Walk r a c :=
        carry (show Closed r (Walk r a), from λ x y u v, Walk.step v u) hc.1 step,
      exact safe ⟨c,p,hc.2⟩ } }
end

theorem possible : Possible red white r ↔ ¬ Clash red white r :=
begin
  split,
  { intro v, cases v with f ok, intro bad, cases bad with a d, cases d with b p,
    exact ok.2.1 b p.2.2 (carry ok.2.2 p.2.1 (ok.1 a p.1)) },
  { intro h, exact ⟨_,(extremal h).1⟩ }
end

/- A procedure evading every improvement survives the reversed arrows. -/
theorem evade : Legal red white (Mix r e) f ↔ Legal red white r f ∧ ¬ Win e f :=
begin
  split,
  { intro h, refine ⟨⟨h.1,h.2.1,λ a b t, h.2.2 a b (or.inl t)⟩,_⟩,
    intro ex, cases ex with a z, cases z with b p,
    exact p.2.1 (h.2.2 b a (or.inr p.1) p.2.2) },
  { intro h, refine ⟨h.1.1,h.1.2.1,_⟩,
    intros a b t ha, cases t with edge amend,
    { exact h.1.2.2 a b edge ha },
    { exact classical.by_contradiction (λ nb, h.2 ⟨b,a,amend,nb,ha⟩) } }
end

theorem each : Each red white r e ↔
  ¬ Clash red white r ∧ Clash red white (Mix r e) :=
begin
  split,
  { intro h, refine ⟨possible.mp h.1,_⟩,
    apply classical.by_contradiction, intro no,
    have t := evade.mp (extremal no).1,
    exact t.2 (h.2 _ t.1) },
  { intro h, refine ⟨possible.mpr h.1,_⟩, intros j ok,
    exact classical.by_contradiction
      (λ bad, possible.mp ⟨j,evade.mpr ⟨ok,bad⟩⟩ h.2) }
end

theorem fixed : Fixed red white r e ↔ ¬ Clash red white r ∧
  ∃ a b, e a b ∧ Down white r a ∧ Least red r b :=
begin
  split,
  { intro h, have w := possible.mp h.1, cases h.2 with a z, cases z with b p,
    exact ⟨w,a,b,p.1,classical.by_contradiction (p.2 _ (extremal w).2).1,
      (p.2 _ (extremal w).1).2⟩ },
  { intro h, cases h.2 with a z, cases z with b p,
    cases p.2.1 with c wc, cases p.2.2 with d rd,
    refine ⟨possible.mpr h.1,a,b,p.1,_⟩, intros j ok,
    exact ⟨λ ja,ok.2.1 c wc.2 (carry ok.2.2 wc.1 ja),
      carry ok.2.2 rd.2 (ok.1 d rd.1)⟩ }
end

/- Can one commit only to the starting file and still retain the weaker
   guarantee? Testing the smallest lawful decision forces a common end. -/
def Start (red white : X → Prop) (r e : X → X → Prop) :=
  Possible red white r ∧ ∃ a, ∀ j, Legal red white r j →
    ∃ b, e a b ∧ ¬ j a ∧ j b

theorem same_start : Start red white r e ↔ Fixed red white r e :=
begin
  split,
  { intro h, have w := possible.mp h.1,
    cases h.2 with a p, cases p _ (extremal w).1 with b q,
    cases q.2.2 with c u, refine ⟨h.1,a,b,q.1,_⟩,
    intros j ok, cases p j ok with z v,
    exact ⟨v.2.1, carry ok.2.2 u.2 (ok.1 c u.1)⟩ },
  { intro h, cases h.2 with a z, cases z with b p,
    exact ⟨h.1,a,λ j ok, ⟨b,p.1,p.2 j ok⟩⟩ }
end

/- Dually the largest lawful decision suffices if the end is fixed first. -/
def Finish (red white : X → Prop) (r e : X → X → Prop) :=
  Possible red white r ∧ ∃ b, ∀ j, Legal red white r j →
    ∃ a, e a b ∧ ¬ j a ∧ j b

theorem same_finish : Finish red white r e ↔ Fixed red white r e :=
begin
  split,
  { intro h, have w := possible.mp h.1, cases h.2 with b p,
    cases p _ (extremal w).2 with a q, refine ⟨h.1,a,b,q.1,_⟩,
    intros j ok, cases p j ok with z v,
    refine ⟨_,v.2.2⟩, intro ja, apply q.2.1,
    intro d, cases d with c u,
    exact ok.2.1 c u.2 (carry ok.2.2 u.1 ja) },
  { intro h, cases h.2 with a z, cases z with b p,
    exact ⟨h.1,b,λ j ok, ⟨a,p.1,p.2 j ok⟩⟩ }
end

/- In the following two tests the obligatory implications R are unchanged. -/
def Simulates (r e g : X → X → Prop) :=
  ∀ a b, e a b → Walk (Mix r g) b a

theorem replace_walk (sim : Simulates r e g) {a b : X} (p : Walk (Mix r e) a b) :
  Walk (Mix r g) a b :=
begin
  induction p with x y path edge ih,
  { exact Walk.stay },
  cases edge with thin thick,
  { exact Walk.step ih (or.inl thin) },
  { exact carry (show Closed (Mix r g) (Walk (Mix r g) a), from
      λ i j l m, Walk.step m l) (sim y x thick) ih }
end

theorem comparison : (∀ p q, Each p q r e → Each p q r g) ↔ Simulates r e g :=
begin
  split,
  { intros h a b edge,
    apply classical.by_contradiction, intro bad,
    let p := λ x, x=b, let q := λ x, x=a,
    have ok : ¬ Clash p q r,
    { intro w, cases w with x t, cases t with y u,
      have xb : x=b := u.1, have ya : y=a := u.2.2,
      apply bad, rw [← xb, ← ya],
      exact carry (show Closed r (Walk (Mix r g) x), from
        λ s t k p, Walk.step p (or.inl k)) u.2.1 Walk.stay },
    have prior : Each p q r e := each.mpr
      ⟨ok,b,a,rfl,Walk.step Walk.stay (or.inr edge),rfl⟩,
    cases (each.mp (h p q prior)).2 with x t, cases t with y u,
    have xb : x=b := u.1, have ya : y=a := u.2.2,
    apply bad, rw [← xb, ← ya], exact u.2.1 },
  { intros sim p q h, have w := each.mp h,
    cases w.2 with x t, cases t with y u,
    exact each.mpr ⟨w.1,x,y,u.1,replace_walk sim u.2.1,u.2.2⟩ }
end

/- A guarantee for an advance choice needs a SINGLE replacement amendment.
   An old amendment with a compulsory implication back is useless already. -/
def Replaces (r e g : X → X → Prop) :=
  ∀ a b, e a b → ¬ Walk r b a → ∃ x y, g x y ∧ Walk r x a ∧ Walk r b y

theorem fixed_comparison : (∀ p q, Fixed p q r e → Fixed p q r g) ↔ Replaces r e g :=
begin
  split,
  { intros h a b edge back,
    let p := λ x, x=b, let q := λ x, x=a,
    have ok : ¬ Clash p q r,
    { intro w, cases w with x t, cases t with y u,
      have xb : x=b := u.1, have ya : y=a := u.2.2,
      apply back, rw [← xb, ← ya], exact u.2.1 },
    have prior : Fixed p q r e := fixed.mpr
      ⟨ok,a,b,edge,⟨a,Walk.stay,rfl⟩,⟨b,rfl,Walk.stay⟩⟩,
    cases (fixed.mp (h p q prior)).2 with x t, cases t with y u,
    cases u.2.1 with i v, cases u.2.2 with j z,
    have ia : i=a := v.2, have jb : j=b := z.1,
    refine ⟨x,y,u.1,_,_⟩,
    { rw [← ia], exact v.1 }, { rw [← jb], exact z.2 } },
  { intros h p q k, have w := fixed.mp k,
    cases w.2 with a t, cases t with b u,
    cases u.2.1 with i v, cases u.2.2 with j z,
    have grow : ∀ x, Closed r (Walk r x) := λ x s t l m, Walk.step m l,
    have back : ¬ Walk r b a :=
      λ path, w.1 ⟨j,i,z.1,carry (grow j) v.1 (carry (grow j) path z.2),v.2⟩,
    cases h a b u.1 back with x t, cases t with y d,
    exact fixed.mpr ⟨w.1,x,y,d.1,
      ⟨i,carry (grow x) v.1 d.2.1,v.2⟩,⟨j,z.1,carry (grow j) d.2.2 z.2⟩⟩ }
end

/- Minutes measured from the hour.  Equality at closing still counts.
   Earlier availability here is an explicit assumption, not a historical fact. -/
def OpenAt (e : X → X → Prop) (d : X → X → ℕ) (t : ℕ) (a b : X) :=
  e a b ∧ t ≤ d a b

theorem earlier (d : X → X → ℕ) {t s : ℕ} (le : t ≤ s) :
  (Each red white r (OpenAt e d s) → Each red white r (OpenAt e d t)) ∧
  (Fixed red white r (OpenAt e d s) → Fixed red white r (OpenAt e d t)) :=
begin
  split,
  { intro h, refine ⟨h.1,_⟩, intros j ok, cases h.2 j ok with a v, cases v with b p,
    exact ⟨a,b,⟨p.1.1,le_trans le p.1.2⟩,p.2⟩ },
  { intro h, cases h.2 with a v, cases v with b p,
    exact ⟨h.1,a,b,⟨p.1.1,le_trans le p.1.2⟩,p.2⟩ }
end

/- A failure at t+1 has a canonical witness: the least rule on the surviving
   graph. It still has a real amendment at t, necessarily expiring at t. -/
theorem last_minute (d : X → X → ℕ) (t : ℕ)
  (before : Each red white r (OpenAt e d t)) :
  ¬ Each red white r (OpenAt e d (t+1)) ↔
  ∃ j, Legal red white (Mix r (OpenAt e d (t+1))) j ∧
    j = Least red (Mix r (OpenAt e d (t+1))) ∧
    ∃ a b, e a b ∧ d a b = t ∧ ¬ j a ∧ j b :=
begin
  split,
  { intro lost,
    have free : ¬ Clash red white (Mix r (OpenAt e d (t+1))) :=
      λ p, lost (each.mpr ⟨possible.mp before.1,p⟩),
    let j := Least red (Mix r (OpenAt e d (t+1))),
    have ok : Legal red white (Mix r (OpenAt e d (t+1))) j := (extremal free).1,
    have v := evade.mp ok,
    cases before.2 j v.1 with a z, cases z with b p,
    refine ⟨j,ok,rfl,a,b,p.1.1,_,p.2⟩,
    apply nat.le_antisymm _ p.1.2,
    cases nat.lt_or_ge t (d a b) with later now,
    { exact false.elim (v.2 ⟨a,b,⟨p.1.1,later⟩,p.2⟩) },
    exact now },
  { intro witness, cases witness with j ok, intro later,
    have v := evade.mp ok.1,
    exact v.2 (later.2 j v.1) }
end

/- Three files, two mandatory decisions and a single unspecified one. -/
inductive File
| bare
| first
| both
open File
def red2 (x : File) := x=both
def white0 (x : File) := x=bare
def none (x y : File) : Prop := false
def trips (x y : File) := (x=bare ∧ y=first) ∨ (x=first ∧ y=both)
def van (x y : File) := x=bare ∧ y=both
def until : File → File → ℕ
| bare _ := 8
| first _ := 17
| both _ := 17
def easy (x : File) := x ≠ bare

theorem two_rules : Legal red2 white0 none easy ∧ Legal red2 white0 none red2 :=
begin
  have hb : both ≠ bare := λ h,File.no_confusion h,
  exact ⟨⟨λ x p k, hb (eq.trans (eq.symm p) k), λ x p k,k p,
    λ a b p, false.elim p⟩,
    ⟨λ x p,p, λ x p k,hb (eq.trans (eq.symm k) p),
    λ a b p,false.elim p⟩⟩
end

theorem gap : Each red2 white0 none trips ∧ ¬ Fixed red2 white0 none trips :=
begin
  split,
  { refine ⟨⟨_,two_rules.1⟩,_⟩, intros j ok,
    cases classical.em (j first) with yes no,
    { exact ⟨bare,first,or.inl ⟨rfl,rfl⟩,ok.2.1 bare rfl,yes⟩ },
    { exact ⟨first,both,or.inr ⟨rfl,rfl⟩,no,ok.1 both rfl⟩ } },
  { intro h, cases h.2 with a z, cases z with b p, cases p.1 with one two,
    { have hb := (p.2 _ two_rules.2).2,
      exact File.no_confusion (eq.trans (eq.symm one.2) hb) },
    { apply (p.2 _ two_rules.1).1,
      exact λ h, File.no_confusion (eq.trans (eq.symm two.1) h) } }
end

theorem clock (t : ℕ) :
  (Each red2 white0 none (OpenAt trips until t) ↔ t ≤ 8) ∧
  (Win (OpenAt trips until t) red2 ↔ t ≤ 17) ∧
  ¬ Fixed red2 white0 none (OpenAt trips until t) :=
begin
  have bound : ∀ x y, trips x y → 8 ≤ until x y ∧ until x y ≤ 17,
  { intros x y p, cases p with u v,
    { rw [u.1], exact ⟨le_refl 8,dec_trivial⟩ },
    { rw [v.1], exact ⟨dec_trivial,le_refl 17⟩ } },
  refine ⟨⟨_,_⟩,⟨_,_⟩,_⟩,
  { intro h, cases h.2 _ two_rules.1 with a z, cases z with b p,
    have ab : a=bare := classical.by_contradiction p.2.1,
    have time := p.1.2, rw [ab] at time, exact time },
  { intro early, refine ⟨gap.1.1,_⟩, intros j ok,
    cases gap.1.2 j ok with a z, cases z with b p,
    exact ⟨a,b,⟨p.1,le_trans early (bound a b p.1).1⟩,p.2⟩ },
  { intro h, cases h with a z, cases z with b p,
    exact le_trans p.1.2 (bound a b p.1.1).2 },
  { intro h, exact ⟨first,both,⟨or.inr ⟨rfl,rfl⟩,h⟩,λ e, File.no_confusion e,rfl⟩ },
  { intro h, cases h.2 with a z, cases z with b p,
    exact gap.2 ⟨h.1,a,b,p.1.1,p.2⟩ }
end

/- Replacing both trips by one express vehicle can improve the nominated
   case even while it fails the guarantee over all red/white markings. -/
theorem express :
  Fixed red2 white0 none van ∧
  Each red2 (λ a,a=first) none trips ∧ ¬ Each red2 (λ a,a=first) none van :=
begin
  have ok : Legal red2 (λ a,a=first) none (λ x,x≠first) :=
    ⟨λ x p h,File.no_confusion (eq.trans (eq.symm p) h),λ x p h,h p,
     λ a b p,false.elim p⟩,
  refine ⟨⟨gap.1.1,bare,both,⟨rfl,rfl⟩,λ j h,⟨h.2.1 bare rfl,h.1 both rfl⟩⟩,
     ⟨⟨_,ok⟩,λ j h,⟨first,both,or.inr ⟨rfl,rfl⟩,h.2.1 first rfl,h.1 both rfl⟩⟩,_⟩,
  intro h, cases h.2 _ ok with x z, cases z with y p,
  apply p.2.1, exact λ k,File.no_confusion (eq.trans (eq.symm p.1.1) k)
end

/- Removing the need to apply can remove every pivotal amendment. -/
theorem universal_grant (h : ∀ x, red x) (ok : Legal red white r f) : ¬ Win e f :=
begin
  intro v, cases v with a z, cases z with b p, exact p.2.1 (ok.1 a (h a))
end

end Relay
