/- Historical reading experiment. Lean 3.42.1, no imports.
   UK 1833 c.103, sections VIII and X. Simplified ordinary case only.
   These arithmetic lemmas are separate from the 144 statements of Right.lean.
   Numbers are whole hours; omitted are silk, standstills, ages, enforcement,
   holidays, breaks, education and many other conditions. -/
namespace SixDays
def Day (x y : ℕ) := x + y ≤ 9
def LocalDay (x y : ℕ) := x ≤ 9 ∧ y ≤ 9

theorem cross_mill : LocalDay 5 5 ∧ ¬ Day 5 5 :=
begin unfold LocalDay Day, exact dec_trivial end

theorem no_separate_mills :
 ¬ ∃ f g : ℕ → Prop, ∀ x y, Day x y ↔ f x ∧ g y :=
begin
 intro p, cases p with f p, cases p with g h,
 have a := (h 5 4).mp (show 5 + 4 ≤ 9, from dec_trivial),
 have b := (h 4 5).mp (show 4 + 5 ≤ 9, from dec_trivial),
 exact cross_mill.2 ((h 5 5).mpr ⟨a.1,b.2⟩)
end

def Daily (m a b c d e f : ℕ) :=
 a ≤ m ∧ b ≤ m ∧ c ≤ m ∧ d ≤ m ∧ e ≤ m ∧ f ≤ m
def Total (a b c d e f : ℕ) := a+b+c+d+e+f ≤ 48
def Fits (a b c d e f : ℕ) := Daily 9 a b c d e f ∧ Total a b c d e f

theorem eight_suffices (a b c d e f : ℕ) (h : Daily 8 a b c d e f) :
 Fits a b c d e f :=
begin
 cases h with ha h, cases h with hb h, cases h with hc h, cases h with hd h, cases h with he hf,
 have r : 8 ≤ 9 := dec_trivial,
 refine ⟨⟨nat.le_trans ha r,nat.le_trans hb r,nat.le_trans hc r,
   nat.le_trans hd r,nat.le_trans he r,nat.le_trans hf r⟩,_⟩,
 have combine := nat.add_le_add (nat.add_le_add (nat.add_le_add (nat.add_le_add
   (nat.add_le_add ha hb) hc) hd) he) hf,
 exact combine
end

theorem more_than_eight : Fits 9 7 8 8 8 8 ∧ ¬ Daily 8 9 7 8 8 8 8 :=
begin
 unfold Fits Daily Total, exact dec_trivial
end

theorem week_matters : Daily 9 9 9 8 8 8 8 ∧ ¬ Total 9 9 8 8 8 8 :=
begin
 unfold Daily Total, exact dec_trivial
end

theorem day_matters : Total 10 6 8 8 8 8 ∧ ¬ Daily 9 10 6 8 8 8 8 :=
begin
 unfold Daily Total, exact dec_trivial
end

/- No two isolated tests, even with different rules and four fixed days,
   can implement the joint test. -/
theorem no_separate_days :
 ¬ ∃ f g : ℕ → Prop, ∀ a b, Fits a b 8 8 8 8 ↔ f a ∧ g b :=
begin
 intro p, cases p with f p, cases p with g h,
 have x := (h 9 7).mp more_than_eight.1,
 have y : Fits 7 9 8 8 8 8, { unfold Fits Daily Total, exact dec_trivial },
 exact week_matters.2 (((h 9 9).mpr ⟨x.1,((h 7 9).mp y).2⟩).2)
end
end SixDays
