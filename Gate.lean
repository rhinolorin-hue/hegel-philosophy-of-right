/- One purchase, before and after an institutional change.
   Lean 3.42.1 core. The timing and cash rules below are editorial
   assumptions; no claim about enforcement in a historical period. -/
namespace Gate

structure Counter :=
(close day trip back price : ℕ)

def valid (a : Counter) :=
  a.trip ≤ a.close ∧ a.trip + a.back ≤ a.day
def last (a : Counter) :=
  min (a.close - a.trip) (a.day - (a.trip + a.back))
def timed (a : Counter) (k : ℕ) :=
  k + a.trip ≤ a.close ∧ k + (a.trip + a.back) ≤ a.day

/- cash k is the amount actually spendable at departure after k work slots. -/
def grows (cash : ℕ → ℕ) := ∀ i j, i ≤ j → cash i ≤ cash j
def can (a : Counter) (cash : ℕ → ℕ) :=
  ∃ k, timed a k ∧ a.price ≤ cash k
def test (a : Counter) (cash : ℕ → ℕ) :=
  valid a ∧ a.price ≤ cash (last a)
def preserves (a b : Counter) :=
  ∀ cash, grows cash → can a cash → can b cash

theorem subtract (u v t : ℕ) :
  u + v ≤ t ↔ v ≤ t ∧ u ≤ t - v :=
begin
  split,
  { intro h, have ok := le_trans (nat.le_add_left v u) h,
    exact ⟨ok, nat.le_of_add_le_add_right (le_trans h (le_of_eq (nat.sub_add_cancel ok).symm))⟩ },
  { intro z, cases z with ok ub, exact le_trans (nat.add_le_add_right ub v) (le_of_eq (nat.sub_add_cancel ok)) }
end

theorem latest (a : Counter) (k : ℕ) :
  timed a k ↔ valid a ∧ k ≤ last a :=
begin
  unfold timed, rw [subtract,subtract],
  exact ⟨λ z, ⟨⟨z.1.1,z.2.1⟩,le_min z.1.2 z.2.2⟩,
    λ z, ⟨⟨z.1.1,le_trans z.2 (min_le_left _ _)⟩,
          ⟨z.1.2,le_trans z.2 (min_le_right _ _)⟩⟩⟩
end

theorem witness (a : Counter) (cash : ℕ → ℕ) :
  test a cash → can a cash :=
λ q, ⟨last a, (latest a (last a)).mpr ⟨q.1,le_refl _⟩, q.2⟩

theorem threshold (a : Counter) {cash : ℕ → ℕ} (mon : grows cash) :
  can a cash ↔ test a cash :=
begin
  refine ⟨_,witness a cash⟩, intro z, cases z with k z,
  have m := (latest a k).mp z.1,
  exact ⟨m.1,le_trans z.2 (mon k (last a) m.2)⟩
end

/- Testing only the last possible departure for every counter is sound
   and complete exactly for non-decreasing wallets. -/
theorem uniform (cash : ℕ → ℕ) :
  (∀ a, can a cash ↔ test a cash) ↔ grows cash :=
begin
  refine ⟨_,λ mon a, threshold a mon⟩,
  intros h i j ij,
  let a : Counter := ⟨j+1,j+2,1,1,cash i⟩,
  have ok : can a cash :=
    ⟨i,⟨nat.add_le_add_right ij 1,nat.add_le_add_right ij 2⟩,le_refl _⟩,
  have paid := ((h a).mp ok).2,
  have t : last a = j,
  { change min (j+1-1) (j+2-2) = j, rw [nat.add_sub_cancel,nat.add_sub_cancel,min_self] },
  rw [t] at paid, exact paid
end

def release (n amount t : ℕ) := if n ≤ t then amount else 0

theorem delayed (n amount : ℕ) : grows (release n amount) :=
begin
  intros i j ij, unfold release,
  by_cases h : n ≤ i,
  { rw [if_pos h,if_pos (le_trans h ij)] },
  { rw [if_neg h], exact nat.zero_le _ }
end

/- For an initially reachable counter, a reform protects access for
   every non-decreasing wallet if and only if three conditions hold.
   The zero price exception is essential. -/
theorem comparison (a b : Counter) (base : valid a) :
  preserves a b ↔ valid b ∧ b.price ≤ a.price ∧
    (b.price = 0 ∨ last a ≤ last b) :=
begin
  split,
  { intro h,
    let flat := λ t : ℕ, a.price,
    have inc : grows flat := λ i j ij, le_refl _,
    have served : can a flat := witness a flat ⟨base,le_refl _⟩,
    have x := (threshold b inc).mp (h flat inc served),
    refine ⟨x.1,x.2,_⟩,
    by_cases enough : last a ≤ last b,
    { exact or.inr enough },
    { left,
      have mon := delayed (last a) a.price,
      have money : a.price ≤ release (last a) a.price (last a),
      { unfold release, rw [if_pos (le_refl _)] },
      have s := (threshold a mon).mpr ⟨base,money⟩,
      have new := ((threshold b mon).mp (h _ mon s)).2,
      unfold release at new, rw [if_neg enough] at new,
      exact nat.eq_zero_of_le_zero new } },
  { intro h, intros cash mon old,
    apply witness, refine ⟨h.1,_⟩,
    cases h.2.2 with free late,
    { rw [free], exact nat.zero_le _ },
    { exact le_trans h.2.1
        (le_trans ((threshold a mon).mp old).2 (mon _ _ late)) } }
end

/- If the original counter cannot be visited at all, preservation is vacuous. -/
theorem empty (a b : Counter) (bad : ¬valid a) : preserves a b :=
λ cash mon h, absurd ((threshold a mon).mp h).1 bad

theorem wages (initial rate : ℕ) : grows (λ t, initial + rate*t) :=
λ i j e, nat.add_le_add_left (nat.mul_le_mul_left rate e) _

def ordinary : Counter := ⟨10,10,2,1,7⟩
def cheap : Counter := ⟨6,10,3,2,4⟩
def later : Counter := ⟨7,10,3,2,4⟩

theorem example_day : can ordinary id ∧ ¬can cheap id ∧ can later id :=
begin
  have pay : grows (id : ℕ → ℕ) := λ _ _ l, l,
  refine ⟨⟨7,⟨nat.le_succ 9,le_refl 10⟩,le_refl 7⟩,_,⟨4,⟨le_refl 7,_⟩,le_refl 4⟩⟩,
  { intro h,
    exact (show ¬ (4:ℕ) ≤ 3, from dec_trivial) ((threshold cheap pay).mp h).2 },
  { exact nat.le_succ 9 }
end
end Gate
