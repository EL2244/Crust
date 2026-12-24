import Mathlib

/-!
# What twists do to the monodromy

This is the arithmetic of Lemma 7.3. The monodromy gives each block of a standard system two numbers modulo `q`. Its
value on the loop around a foot is the *weight* `w`, and its value on the path to that foot is the *offset* `m`. The
weight of a hole is the paper's `ρᵢ`, and its offset tells which of the points above it the path leads to. Twists never
change the weights of the holes, and we show that there is no other invariant.

The twists about one foot and about two feet add `M w` to the offsets, for any symmetric matrix `M`. If the weights
generate `ℤ/q`, then `M w` can be any vector at all. This replaces the paper's argument, which treats one prime at a
time. Euclid's algorithm on each handle makes the weights generate.
-/

noncomputable section

namespace MappingClasses

namespace Moves

variable {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} [NeZero q] {handle : κ → Prop}
  {P : (κ → ZMod q) → (κ → ZMod q) → Prop} {w w' m m' : κ → ZMod q}

/-- The two twists of a handle, which add one of its numbers to the other, lead from `a, b` to `a', b'` and back. -/
def Shears (a b a' b' : ZMod q) : Prop :=
  ∀ R : ZMod q → ZMod q → Prop, (∀ a b, R a b → R (a + b) b ∧ R a (b + a)) → (R a b ↔ R a' b')

omit [NeZero q] in
theorem Shears.trans {a b a' b' a'' b'' : ZMod q} (h : Shears a b a' b') (h' : Shears a' b' a'' b'') :
    Shears a b a'' b'' := fun R hR => (h R hR).trans (h' R hR)

private theorem iff_add_mul {R : ZMod q → Prop} {b : ZMod q} (h : ∀ a, R a → R (a + b)) (a z : ZMod q) :
    R a ↔ R (a + z * b) := by
  have forward (a z : ZMod q) (ha : R a) : R (a + z * b) := by
    rw [← ZMod.natCast_zmod_val z]
    induction z.val with
    | zero => simpa using ha
    | succ n ih => simpa [add_mul, add_assoc] using h _ ih
  exact ⟨forward a z, fun ha => by simpa using forward _ (-z) ha⟩

theorem Shears.left {a b a' : ZMod q} (z : ZMod q) (h : a + z * b = a') : Shears a b a' b := fun R hR =>
  h ▸ iff_add_mul (R := (R · b)) (fun a ha => (hR a b ha).1) a z

theorem Shears.right {a b b' : ZMod q} (z : ZMod q) (h : b + z * a = b') : Shears a b a b' := fun R hR =>
  h ▸ iff_add_mul (R := R a) (fun b hb => (hR a b hb).2) b z

/-- Euclid's algorithm. -/
theorem shears_gcd (a b : ℕ) : Shears (q := q) a b (a.gcd b) 0 ∧ Shears (q := q) b a (a.gcd b) 0 := by
  induction a, b using Nat.gcd.induction with
  | H0 b => simpa using ⟨(Shears.left 1 (by simp)).trans (.right (-1) (by simp)), .left 0 (by simp)⟩
  | H1 a b _ ih =>
    have rest : (b : ZMod q) + -(b / a : ℕ) * a = (b % a : ℕ) := by
      have := congrArg (Nat.cast : ℕ → ZMod q) (Nat.mod_add_div b a)
      push_cast at this
      linear_combination -this
    rw [Nat.gcd_rec a b]
    exact ⟨(Shears.right _ rest).trans ih.2, (Shears.left _ rest).trans ih.1⟩

variable (handle P) in
/-- The property `P` of the weights and offsets survives the three kinds of twist. -/
structure SurvivesTwists : Prop where
  twist : ∀ {w m} i, P w m → P w (m + Pi.single i (w i))
  twist_pair : ∀ {w m} i j, i ≠ j → P w m → P w (m + (Pi.single i (w j) + Pi.single j (w i)))
  shear : ∀ {w m} i, handle i → P w m → P (w + Pi.single i (m i)) m

variable (handle) in
/-- The monodromy is onto: the weights, together with the offsets of the handles, generate `ℤ/q`. -/
def Generates (w m : κ → ZMod q) : Prop :=
  ∀ N : AddSubgroup (ZMod q), (∀ k, w k ∈ N ∧ (handle k → m k ∈ N)) → 1 ∈ N

private theorem vector_induction {Q : (κ → ZMod q) → Prop} (zero : Q 0) (step : ∀ s i, Q s → Q (s + Pi.single i 1))
    (s : κ → ZMod q) : Q s := by
  suffices ∀ t, Q t → Q (t + s) by simpa using this 0 zero
  refine Pi.single_induction (fun s => ∀ t, Q t → Q (t + s)) s (by simp)
    (fun s s' h h' t ht => add_assoc t s s' ▸ h' _ (h t ht)) fun i z t ht => ?_
  have := (iff_add_mul (b := 1) (R := fun z => Q (t + Pi.single i z))
    (fun z hz => by simpa [Pi.single_add, add_assoc] using step _ i hz) 0 z).1 (by simpa using ht)
  rwa [zero_add, mul_one] at this

namespace SurvivesTwists

variable (h : SurvivesTwists handle P)
include h

/-- If the weights generate, then the offsets can be anything. -/
theorem any_offsets {s : κ → ZMod q} (one : w ⬝ᵥ s = 1) (hP : P w m) (m' : κ → ZMod q) : P w m' := by
  let Shift (t : κ → ZMod q) := ∀ m, P w m → P w (m + t)
  have zero : Shift 0 := by simp [Shift]
  have add {t t' t''} (ht : Shift t) (ht' : Shift t') (eq : ∀ k, t k + t' k = t'' k) : Shift t'' := fun m hm => by
    simpa only [add_assoc, show t + t' = t'' from funext eq] using ht' _ (ht m hm)
  have pair (i j) : Shift (Pi.single i (w j) + Pi.single j (w i)) := by
    obtain rfl | ne := eq_or_ne i j
    exacts [add (fun _ => h.twist i) (fun _ => h.twist i) fun _ => rfl, fun _ => h.twist_pair i j ne]
  -- Use the symmetric matrices `s eᵢᵀ + eᵢ sᵀ` and `s sᵀ`. If `w ⬝ᵥ s = 1`, they shift by `wᵢ s + eᵢ` and by `s`.
  have mixed (i) (s : κ → ZMod q) : Shift (w i • s + Pi.single i (w ⬝ᵥ s)) := by
    induction s using vector_induction with
    | zero => simpa using zero
    | step s j ih => exact add ih (pair i j) fun k => by simp [Pi.single_apply]; split_ifs <;> ring
  have square (s : κ → ZMod q) : Shift ((w ⬝ᵥ s) • s) := by
    induction s using vector_induction with
    | zero => simpa using zero
    | step s j ih =>
      exact add (add ih (mixed j s) fun _ => rfl) (fun _ => h.twist j) fun k => by
        simp [Pi.single_apply]; split_ifs <;> ring
  have multiple (z : ZMod q) : Shift (z • s) := by
    simpa using (iff_add_mul (b := 1) (R := fun z => Shift (z • s))
      (fun z hz => add hz (square s) fun k => by simp [one, add_mul]) 0 z).1 (by simpa using zero)
  have all (t) : Shift t := vector_induction zero
    (fun t i ht => add ht (add (multiple (-w i)) (mixed i s) fun _ => rfl) fun k => by simp [one]) t
  simpa using all (m' - m) m hP

/-- The handles can be sheared one after another. -/
theorem iff_of_shears (shears : ∀ k, handle k ∧ Shears (w k) (m k) (w' k) (m' k) ∨ w k = w' k ∧ m k = m' k) :
    P w m ↔ P w' m' := by
  suffices ∀ I : Finset κ, P w m ↔ P (fun k => if k ∈ I then w' k else w k) fun k => if k ∈ I then m' k else m k by
    simpa using this .univ
  intro I
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I new ih =>
    let R (a b : ZMod q) := P (fun k => if k = i then a else if k ∈ I then w' k else w k)
      fun k => if k = i then b else if k ∈ I then m' k else m k
    have : R (w i) (m i) ↔ R (w' i) (m' i) := by
      obtain ⟨hi, shears⟩ | ⟨hw, hm⟩ := shears i
      · refine shears R fun a b hR => ⟨?_, ?_⟩
        · exact (congrArg (P · _) (by ext k; by_cases k = i <;> simp [*])).mp (h.shear i hi hR)
        · exact (congrArg (P _) (by ext k; by_cases k = i <;> simp [*])).mp (h.twist i hR)
      · rw [hw, hm]
    refine ih.trans (((congrArg₂ P ?_ ?_).to_iff.trans this).trans (congrArg₂ P ?_ ?_).to_iff) <;>
      ext k <;> by_cases eq : k = i <;> simp [eq, new]

open Classical in
/-- In the normal form, the handles have weight one and all offsets are zero. -/
theorem iff_normal (onto : Generates handle w m) : P w m ↔ P (fun k => if handle k then 1 else w k) 0 := by
  let v (k : κ) : ZMod q := if handle k then (w k).val.gcd (m k).val else w k
  obtain ⟨s, one⟩ : ∃ s : κ → ZMod q, v ⬝ᵥ s = 1 := by
    let combine : (κ → ZMod q) →+ ZMod q := .mk' (v ⬝ᵥ ·) (dotProduct_add v)
    have mem (k z) : v k * z ∈ combine.range := ⟨Pi.single k z, dotProduct_single ..⟩
    have multiple (k) (hk : handle k) (z : ZMod q) : (w k).val.gcd (m k).val ∣ z.val → z ∈ combine.range :=
      fun ⟨n, eq⟩ => by simpa only [v, ite_eq_left hk, ← Nat.cast_mul, ← eq, ZMod.natCast_zmod_val] using mem k n
    refine onto combine.range fun k => ⟨?_, fun hk => multiple k hk _ (Nat.gcd_dvd_right ..)⟩
    by_cases hk : handle k
    exacts [multiple k hk _ (Nat.gcd_dvd_left ..), by simpa only [v, ite_eq_right hk, mul_one] using mem k 1]
  calc P w m
    _ ↔ P v fun k => if handle k then 0 else m k := h.iff_of_shears fun k => by
      by_cases hk : handle k
      exacts [.inl (by simpa [v, hk] using (shears_gcd (q := q) (w k).val (m k).val).1), by simp [v, hk]]
    _ ↔ P v fun k => if handle k then 1 - v k else 0 := ⟨(h.any_offsets one · _), (h.any_offsets one · _)⟩
    _ ↔ _ := h.iff_of_shears fun k => by
      by_cases hk : handle k
      · simp only [ite_eq_left hk]
        exact .inl ⟨hk, (Shears.left 1 (by simp)).trans (.right (v k - 1) (by simp))⟩
      · simp [v, hk]

/-- Any two monodromies that are onto, and give the holes the same weights, differ by twists. -/
theorem transitive (onto : Generates handle w m) (onto' : Generates handle w' m') (same : ∀ k, ¬ handle k → w' k = w k)
    (hP : P w m) : P w' m' := by
  rw [h.iff_normal onto] at hP
  rw [h.iff_normal onto']
  exact (congrArg (P · 0) (funext fun k => by split_ifs with hk; exacts [rfl, same k hk])).mpr hP

end SurvivesTwists

end Moves

end MappingClasses
