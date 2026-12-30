/- One unannounced change. An answer can start at any available s at or
   after the change t and needs to finish no later than the cutoff d t.
   No competition for the same slot, no guarantee of political influence.
   Lean 3.42.1, core only. -/
namespace Window

def answer (a : ℕ → Prop) (f d : ℕ → ℕ) (t : ℕ) :=
  ∃ s, a s ∧ t ≤ s ∧ f s ≤ d t
def cover (n : ℕ) (a : ℕ → Prop) (f d : ℕ → ℕ) :=
  ∀ t, t ≤ n → answer a f d t
def starts (n : ℕ) (a : ℕ → Prop) (f d : ℕ → ℕ) :=
  answer a f d 0 ∧ ∀ t, t < n → a t → answer a f d (t+1)
def drops (n : ℕ) (a : ℕ → Prop) (f d : ℕ → ℕ) :=
  ∀ t, t < n → d (t+1) < d t → answer a f d (t+1)
def forward (n : ℕ) (d : ℕ → ℕ) :=
  ∀ t, t < n → d t ≤ d (t+1)
def feasible (n : ℕ) (d : ℕ → ℕ) :=
  ∀ t, t ≤ n → t ≤ d t

/- Test zero, the slot just after each opening, and every deadline drop. -/
theorem pivots (n : ℕ) (a : ℕ → Prop) (f d : ℕ → ℕ) :
  cover n a f d ↔ starts n a f d ∧ drops n a f d :=
begin
  split,
  { intro h, exact ⟨⟨h 0 (nat.zero_le _), λ t b _, h (t+1) b⟩, λ t b _, h (t+1) b⟩ },
  intro h, intro t, induction t with k ih,
  { exact λ _, h.1.1 },
  intro b,
  cases nat.lt_or_ge (d (k+1)) (d k) with lt ge,
  { exact h.2 k b lt },
  cases ih (le_trans (nat.le_succ _) b) with s hs,
  cases nat.lt_or_ge k s with early past,
  { exact ⟨s,hs.1,early,le_trans hs.2.2 ge⟩ },
  have eq := nat.le_antisymm past hs.2.1,
  subst s, exact h.1.2 k b hs.1
end

theorem ordered (n : ℕ) (a : ℕ → Prop) (f d : ℕ → ℕ) (up : forward n d) :
  cover n a f d ↔ starts n a f d :=
begin
  have no_drop : drops n a f d,
  { intros t b lt, exact absurd (nat.lt_of_le_of_lt (up t b) lt) (nat.lt_irrefl _) },
  exact ⟨λ h, ((pivots n a f d).mp h).1, λ h, (pivots n a f d).mpr ⟨h,no_drop⟩⟩
end

/- With instantaneous completion it is possible to pass every opening
   test and still miss one change. This constructs the witness at any drop. -/
theorem hidden (n : ℕ) (d : ℕ → ℕ) (good : feasible n d)
  (k : ℕ) (kn : k < n) (fall : d (k+1) < d k) :
  ∃ a, starts n a id d ∧ ¬ answer a id d (k+1) :=
begin
  let a := λ s : ℕ, s < k ∨ d (k+1) < s,
  have left : ∀ t, t ≤ k → answer a id d t,
  { intros t b, cases nat.lt_or_ge t k with lt ge,
    { exact ⟨t,or.inl lt,le_refl _,good t (le_trans b (nat.le_of_lt kn))⟩ },
    have eq := nat.le_antisymm b ge, subst t,
    exact ⟨d k,or.inr fall,good k (nat.le_of_lt kn),le_refl _⟩ },
  refine ⟨a,⟨left 0 (nat.zero_le _),_⟩,_⟩,
  { intros t b ht, cases ht with lt gt,
    { exact left (t+1) lt },
    exact ⟨t+1,or.inr (nat.lt_succ_of_le (nat.le_of_lt gt)),le_refl _,good (t+1) b⟩ },
  { intro q, cases q with s hs, cases hs.1 with lt gt,
    { exact nat.lt_irrefl k (nat.lt_trans hs.2.1 lt) },
    exact nat.lt_irrefl s (nat.lt_of_le_of_lt hs.2.2 gt) }
end

theorem universal (n : ℕ) (d : ℕ → ℕ) (good : feasible n d) :
  (∀ a, starts n a id d → cover n a id d) ↔ forward n d :=
begin
  split,
  { intros h k kn,
    cases nat.lt_or_ge (d (k+1)) (d k) with lt ge,
    { cases hidden n d good k kn lt with a miss,
      exact absurd (h a miss.1 (k+1) kn) miss.2 },
    exact ge },
  exact λ up a, (ordered n a id d up).mpr
end

/- Compare two rules by every available set and every completion clock.
   A reply may take no time. Completion need not be increasing. -/
def keeps (n : ℕ) (d e : ℕ → ℕ) :=
  ∀ a (f : ℕ → ℕ), (∀ s, s ≤ f s) → cover n a f d → cover n a f e
def later_test (n : ℕ) (d e : ℕ → ℕ) :=
  ∀ t, t ≤ n → ∃ u, t ≤ u ∧ u ≤ n ∧ d u ≤ e t

theorem later (n : ℕ) (d e : ℕ → ℕ) (p : later_test n d e)
  (a : ℕ → Prop) (f : ℕ → ℕ) (h : cover n a f d) :
  cover n a f e :=
begin
  intros t b, cases p t b with u hu, cases h u hu.2.1 with s hs,
  exact ⟨s,hs.1,le_trans hu.1 hs.2.1,le_trans hs.2.2 hu.2.2⟩
end

theorem comparison (n : ℕ) (d e : ℕ → ℕ) (good : feasible n d) :
  keeps n d e ↔ later_test n d e :=
begin
  refine ⟨_,λ p a f _,later n d e p a f⟩,
  intro keep,
  let a := λ s : ℕ, s ≤ n,
  let f := λ s, max s (d s),
  have service : cover n a f d :=
    λ t b, ⟨t,b,le_refl _,max_le (good t b) (le_refl _)⟩,
  intros t b, cases keep a f (λ s,le_max_left _ _) service t b with u hu,
  exact ⟨u,hu.2.1,hu.1,le_trans (le_max_right _ _) hu.2.2⟩
end

theorem impossible (n : ℕ) (d e : ℕ → ℕ) (bad : ¬ feasible n d) :
  keeps n d e :=
begin
  intros a f after h, apply absurd _ bad, intros t b,
  cases h t b with s hs, exact le_trans hs.2.1 (le_trans (after s) hs.2.2)
end

/- A suffix minimum is witnessed at a permitted change, not just an infimum. -/
def least (n : ℕ) (d : ℕ → ℕ) (t r : ℕ) :=
  (∃ u, t ≤ u ∧ u ≤ n ∧ d u = r) ∧
  ∀ u, t ≤ u → u ≤ n → r ≤ d u

theorem attain (d : ℕ → ℕ) (t n : ℕ) (b : t ≤ n) :
  ∃ r, least n d t r :=
begin
  induction b with k tk ih,
  { refine ⟨d t,⟨t,le_refl _,le_refl _,rfl⟩,_⟩,
    intros u x y, exact le_of_eq (congr_arg d (nat.le_antisymm x y)) },
  cases ih with r m,
  cases nat.lt_or_ge (d (k+1)) r with lt ge,
  { refine ⟨d (k+1),⟨k+1,nat.le_succ_of_le tk,le_refl _,rfl⟩,_⟩,
    intros u x y, cases nat.lt_or_ge u (k+1) with a b,
    { exact le_trans (nat.le_of_lt lt) (m.2 u x (nat.le_of_lt_succ a)) },
    exact le_of_eq (congr_arg d (nat.le_antisymm b y)) },
  cases m.1 with w hw, refine ⟨r,⟨w,hw.1,nat.le_succ_of_le hw.2.1,hw.2.2⟩,_⟩,
  intros u x y, cases nat.lt_or_ge u (k+1) with a b,
  { exact m.2 u x (nat.le_of_lt_succ a) },
  exact le_trans ge (le_of_eq (congr_arg d (nat.le_antisymm b y)))
end

def adjusted (n : ℕ) (d r : ℕ → ℕ) :=
  ∀ t, t ≤ n → least n d t (r t)

theorem tabulate (n : ℕ) (d : ℕ → ℕ) : ∃ r, adjusted n d r :=
begin
  have part : ∀ m, m ≤ n → ∃ r : ℕ → ℕ, ∀ t, t ≤ m → least n d t (r t),
  { intro m, induction m with k ih,
    { intro b, cases attain d 0 n b with c hc, refine ⟨λ _,c,_⟩,
      intros t bound, have eq := nat.eq_zero_of_le_zero bound,
      rw [eq], exact hc },
    { intro b, cases ih (le_trans (nat.le_succ _) b) with prev ok,
      cases attain d (k+1) n b with c hc,
      refine ⟨λ t,if t ≤ k then prev t else c,_⟩, intros t bound,
      cases nat.lt_or_ge k t with hi lo,
      { have eq := nat.le_antisymm hi bound, have ne : ¬ t ≤ k :=
          λ bad, nat.lt_irrefl t (nat.lt_of_le_of_lt bad hi),
        rw [if_neg ne, ←eq], exact hc },
      { rw [if_pos lo], exact ok t lo } } },
  exact part n (le_refl _)
end

theorem increasing (n : ℕ) (d r : ℕ → ℕ) (p : adjusted n d r) :
  forward n r :=
begin
  intros k b, cases (p (k+1) b).1 with s hs,
  have le := (p k (nat.le_of_lt b)).2 s (le_trans (nat.le_succ k) hs.1) hs.2.1,
  exact le_trans le (le_of_eq hs.2.2)
end

theorem normalize (n : ℕ) (d r : ℕ → ℕ) (p : adjusted n d r)
  (a : ℕ → Prop) (f : ℕ → ℕ) :
  cover n a f d ↔ cover n a f r :=
begin
  have one : later_test n d r,
  { intros t b, cases (p t b).1 with u hu, exact ⟨u,hu.1,hu.2.1,le_of_eq hu.2.2⟩ },
  have two : later_test n r d :=
    λ t b, ⟨t,le_refl _,b,(p t b).2 t (le_refl _) b⟩,
  exact ⟨later n d r one a f,later n r d two a f⟩
end

theorem shortcut (n : ℕ) (d r : ℕ → ℕ) (p : adjusted n d r)
  (a : ℕ → Prop) (f : ℕ → ℕ) :
  cover n a f d ↔ starts n a f r :=
iff.trans (normalize n d r p a f) (ordered n a f r (increasing n d r p))

theorem scale (n : ℕ) (d e r q : ℕ → ℕ) (p : adjusted n d r)
  (z : adjusted n e q) (good : feasible n d) :
  keeps n d e ↔ ∀ t, t ≤ n → r t ≤ q t :=
begin
  split,
  { intros h t b, cases (z t b).1 with u hu,
    cases (comparison n d e good).mp h u hu.2.1 with v hv,
    exact le_trans ((p t b).2 v (le_trans hu.1 hv.1) hv.2.1)
      (le_trans hv.2.2 (le_of_eq hu.2.2)) },
  { intro h, apply (comparison n d e good).mpr,
    intros t b, cases (p t b).1 with u hu,
    exact ⟨u,hu.1,hu.2.1,le_trans (le_of_eq hu.2.2)
      (le_trans (h t b) ((z t b).2 t (le_refl _) b))⟩ }
end

end Window
