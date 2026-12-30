/- An editorial model for the bread ledger. Lean 3.42.1, core only.
   No theorem about moral goodness or Hegel. Counts, not persons' identities.
   Each dated row stores (admitted requests, other requests rejected at entry).
   Requests in the two columns are disjoint by assumption. Each asks for one unit.
   The procurement policy can use the entire public past of (issued, returned).
   The most recent entry goes first. -/
namespace Ledger
def history := list (ℕ × ℕ)
def demand (r : ℕ × ℕ) : ℕ := r.1 + r.2
def visible (q : ℕ) (r : ℕ × ℕ) : ℕ × ℕ :=
 (min q r.1, q - min q r.1)
def book (order : history → ℕ) (w : ℕ → ℕ × ℕ) : ℕ → history
| 0 := []
| (n+1) := let h := book n in visible (order h) (w n) :: h

theorem indistinguishable (order : history → ℕ) (w v : ℕ → ℕ × ℕ)
  (same : ∀ i, (w i).1 = (v i).1) (t : ℕ) :
  book order w t = book order v t :=
begin
  induction t with t ih,
  { refl },
  { change visible (order (book order w t)) (w t) :: book order w t =
           visible (order (book order v t)) (v t) :: book order v t,
    unfold visible, rw [ih, same t] }
end

/- Regardless of how far procurement reacts to the ledger, it cannot
   recover every day's full request count in all such environments. -/
theorem no_exact (order : history → ℕ) (t : ℕ) :
 ¬ ∃ g : history → ℕ, ∀ w : ℕ → ℕ × ℕ,
          g (book order w (t+1)) = demand (w t) :=
begin
 intro ex, cases ex with g h,
 have z := h (λ _, (12,0)),
 have o := h (λ _, (12,1)),
 have e := indistinguishable order (λ _, (12,0)) (λ _, (12,1)) (λ _, rfl) (t+1),
 rw [e] at z,
 exact (show (12:ℕ) ≠ 13, from dec_trivial) (z.symm.trans o)
end

def refused (q : ℕ) (r : ℕ × ℕ) := (r.1 - min q r.1) + r.2
theorem recover (q : ℕ) (r : ℕ × ℕ) :
 (visible q r).1 + refused q r = demand r :=
begin
 change min q r.1 + (r.1 - min q r.1 + r.2) = r.1 + r.2,
 rw [← nat.add_assoc, nat.add_sub_of_le (min_le_right q r.1)]
end

/- One extra bit (someone turned away) is insufficient for exact totals. -/
theorem flag_gap : ∃ a b : ℕ × ℕ, visible 12 a = visible 12 b ∧
 (0 < refused 12 a ↔ 0 < refused 12 b) ∧ demand a ≠ demand b :=
begin
 refine ⟨(12,1),(12,2),rfl,_,_⟩,
 { exact ⟨λ _, (show 0 < (2:ℕ), from dec_trivial),λ _, (show 0 < (1:ℕ), from dec_trivial)⟩ },
 { exact (show (13:ℕ) ≠ 14, from dec_trivial) }
end

/- Separate experiment. Only here do we impose the last-issue rule.
   One observation per period, no rounding, no reserve, no exemptions.
   This is not the quarterly averaging contract in the story. -/
def stock (initial : ℕ) (admitted : ℕ → ℕ) : ℕ → ℕ
| 0 := initial
| (n+1) := min (stock n) (admitted n)

theorem ceiling (s : ℕ) (a : ℕ → ℕ) (i n : ℕ) :
 stock s a (i+1+n) ≤ a i :=
begin
 induction n with n ih,
 { exact min_le_right _ _ },
 { exact le_trans (min_le_left _ _) ih }
end
theorem threshold (s : ℕ) (a : ℕ → ℕ) (k n : ℕ) :
 k ≤ stock s a n ↔ k ≤ s ∧ ∀ j, j < n → k ≤ a j :=
begin
 induction n with n ih,
 { exact ⟨λ h, ⟨h,λ j hj,absurd hj (nat.not_lt_zero _)⟩,λ h,h.1⟩ },
 { change k ≤ min (stock s a n) (a n) ↔ _,
   split,
   { intro h,
     have x := ih.mp (le_trans h (min_le_left _ _)),
     refine ⟨x.1,_⟩, intros j hj,
     cases nat.lt_or_ge j n with l e,
     { exact x.2 j l },
     { rw [nat.le_antisymm (nat.le_of_lt_succ hj) e], exact le_trans h (min_le_right _ _) } },
   { intro ex, cases ex with h g, apply le_min,
     { exact ih.mpr ⟨h,λ j l,g j (nat.lt_succ_of_lt l)⟩ },
     { exact g n (nat.lt_succ_self _) } } }
end

/- A third experiment. Constant daily order q, days d>0, issued
   total x and aggregate returns u. All deliveries accounted for.
   Two possible rounding conventions. No rounding rule is attributed
   to the old manuscript or to any historical institution. -/
theorem down (q d x u : ℕ) (days : 0 < d)
 (accounts : x + u = q * d) : x / d < q ↔ 0 < u :=
begin
 rw [nat.div_lt_iff_lt_mul _ _ days, ← accounts],
 exact ⟨λ h,nat.lt_of_add_lt_add_left (show x + 0 < x + u,from h),
        λ h,nat.add_lt_add_left h x⟩
end

def up (x d : ℕ) := (x + (d-1)) / d
theorem up_drop (q d x u : ℕ) (days : 0 < d)
 (accounts : x + u = q * d) : up x d < q ↔ d ≤ u :=
begin
 unfold up,
 rw [nat.div_lt_iff_lt_mul _ _ days, ← accounts],
 have restore : d-1+1 = d := nat.sub_add_cancel days,
 split,
 { intro h,
   have k : d-1 < u := nat.lt_of_add_lt_add_left h,
   have z : d-1+1 ≤ u := k, rw [restore] at z, exact z },
 { intro h, apply nat.add_lt_add_left,
   exact (show d-1+1 ≤ u, by rw [restore]; exact h) }
end
end Ledger
