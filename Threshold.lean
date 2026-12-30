/- Two independent reading experiments prompted by §§67 and 101.
   Lean 3.42.1, no library imports. All numbers are formal units.
   A report is sent before the proposed extra duration is known.
   The second experiment concerns abstract order, not a sentence. -/
namespace Threshold

variables {W M : Type}

/- A history w, total already used, admissible prefix total w ≤ cap.
   Later questions ask for any additional natural number of units. -/
def Exact (cap : ℕ) (total : W → ℕ) (send : W → M)
  (allow : M → ℕ → Prop) : Prop :=
∀ w, total w ≤ cap → ∀ next, allow (send w) next ↔ total w + next ≤ cap

def Separates (cap : ℕ) (total : W → ℕ) (send : W → M) : Prop :=
∀ a b, total a ≤ cap → total b ≤ cap → send a = send b → total a = total b

theorem cancel_common {a b c : ℕ} (h : a+c ≤ b+c) : a ≤ b :=
begin
  induction c with c ih,
  { exact h },
  { exact ih (nat.le_of_succ_le_succ h) }
end

theorem comparison {cap : ℕ} {total : W → ℕ} {send : W → M}
  {allow : M → ℕ → Prop} (h : Exact cap total send allow)
  (a b : W) (ha : total a ≤ cap) (hb : total b ≤ cap)
  (e : send a = send b) : total a ≤ total b :=
begin
  let y := cap - total b,
  have fill : total b + y = cap := nat.add_sub_of_le hb,
  have ok : allow (send b) y := (h b hb y).mpr (le_of_eq fill),
  have yes : allow (send a) y, { rw [e], exact ok },
  have bound := (h a ha y).mp yes,
  exact cancel_common (nat.le_trans bound (le_of_eq fill.symm))
end

theorem necessary {cap : ℕ} {total : W → ℕ} {send : W → M}
  {allow : M → ℕ → Prop} (h : Exact cap total send allow) :
  Separates cap total send :=
begin
  intros a b ha hb e,
  exact nat.le_antisymm (comparison h a b ha hb e) (comparison h b a hb ha e.symm)
end

/- A relational decoder. Impossible reports need no arbitrary representative. -/
def decode (cap : ℕ) (total : W → ℕ) (send : W → M) (m : M) (y : ℕ) : Prop :=
∃ w, total w ≤ cap ∧ send w = m ∧ total w + y ≤ cap

theorem sufficient {cap : ℕ} {total : W → ℕ} {send : W → M}
  (sep : Separates cap total send) : Exact cap total send (decode cap total send) :=
begin
  intros a ha y,
  split,
  { intro h, cases h with b h, cases h with hb p, cases p with e p,
    have same := sep b a hb ha e,
    rw [same] at p, exact p },
  { intro ok, exact ⟨a,ha,rfl,ok⟩ }
end

theorem criterion (cap : ℕ) (total : W → ℕ) (send : W → M) :
  (∃ allow, Exact cap total send allow) ↔ Separates cap total send :=
begin
  split,
  { intro h, cases h with allow h, exact necessary h },
  { intro sep, exact ⟨decode cap total send, sufficient sep⟩ }
end

theorem total_suffices (cap : ℕ) (total : W → ℕ) :
  Exact cap total total (λ used y, used + y ≤ cap) :=
λ w _ y, iff.rfl

theorem remaining_suffices (cap : ℕ) (total : W → ℕ) :
  Exact cap total (λ w, cap - total w) (λ left y, y ≤ left) :=
begin
  intros w hw y, change y ≤ cap - total w ↔ total w + y ≤ cap,
  have fill := nat.add_sub_of_le hw,
  split,
  { intro h, exact nat.le_trans (nat.add_le_add_left h (total w)) (le_of_eq fill) },
  { intro h, have r := nat.le_trans h (le_of_eq fill.symm),
    rw [nat.add_comm (total w) y,nat.add_comm (total w) (cap - total w)] at r,
    exact cancel_common r }
end

/- Two venues and two histories. The roster itself need not be transmitted. -/
def both (z : ℕ × ℕ) : ℕ := z.1 + z.2

theorem venues :
  Exact 9 both both (λ used y, used + y ≤ 9) ∧
  both (2,3) = both (4,1) ∧ ((2,3) : ℕ × ℕ) ≠ (4,1) :=
begin
  refine ⟨total_suffices 9 both,rfl,_⟩, exact dec_trivial
end

/- If the next question is fixed before the message is prepared, a single
   decision can merge distinct totals that Exact would have to separate. -/
def one_question (used : ℕ) : bool := if used + 1 ≤ 9 then tt else ff

theorem restricted :
  (∀ x, one_question x = tt ↔ x + 1 ≤ 9) ∧ one_question 2 = one_question 5 ∧
  ¬ (∃ allow, Exact 9 (λ x : ℕ, x) one_question allow) :=
begin
  have e : one_question 2 = one_question 5 := rfl,
  refine ⟨_,e,_⟩,
  { intro x, unfold one_question, by_cases h : x + 1 ≤ 9,
    { rw [if_pos h], exact ⟨λ _,h,λ _,rfl⟩ },
    { rw [if_neg h], split, { intro f, cases f }, { intro x, exact absurd x h } } },
  { intro ex, have sep := (criterion 9 (λ x : ℕ, x) one_question).mp ex,
    have impossible : (2 : ℕ) = 5 := sep 2 5 dec_trivial dec_trivial e,
    cases impossible }
end

/- Positive, ordered, first unit fixed. All higher levels can be shifted. -/
def scale (k : ℕ) : ℕ → ℕ
| 0 := 1
| (nat.succ i) := nat.succ (nat.succ (i+k))

theorem rising (k : ℕ) : ∀ i, scale k i < scale k (i+1)
| 0 := nat.succ_lt_succ (nat.succ_pos (0+k))
| (nat.succ i) :=
begin
  change nat.succ (nat.succ (i+k)) < nat.succ (nat.succ (nat.succ i+k)),
  rw [nat.succ_add], exact nat.lt_succ_self _
end

theorem ordered (k i j : ℕ) (h : i < j) : scale k i < scale k j :=
begin
  induction h with j hj ih,
  { exact rising k i },
  { exact nat.lt_trans ih (rising k j) }
end

theorem normalized (k : ℕ) : scale k 0 = 1 ∧ ∀ i, 0 < scale k i :=
begin
  refine ⟨rfl,_⟩, intro i, cases i,
  { exact nat.succ_pos 0 }, { exact nat.succ_pos _ }
end

theorem recover_parameter (k l : ℕ) (h : scale k 1 = scale l 1) : k = l :=
begin
  change nat.succ (nat.succ (0+k)) = nat.succ (nat.succ (0+l)) at h,
  rw [nat.zero_add,nat.zero_add] at h,
  exact nat.succ.inj (nat.succ.inj h)
end
end Threshold
