import OilAndVinegar.Mosaic.Square

/-!
# The parts of the construction take polynomial time

A box of constant side and logarithmic dimension has polynomially many points, and the rest is linear algebra. The
lemmas here are rules for the tactic `polytime`, which proves them by following the definitions.
-/

noncomputable section
namespace OilAndVinegar.Mosaic
open Complexity

variable {F : Type} [Field F] [Fintype F] [Coded F] {m M Q : ℕ} {α : Type} {e : α → Tree} {d z D s t : α → ℕ}

/-! ## Index types and sizes -/

@[ptime] theorem listed_box (hd : PTime e d) (small : PBound e fun a => 2 ^ d a) : Listed e fun a => Box M (d a) :=
  .words hd small

@[ptime] theorem listed_word (hd : PTime e d) (small : PBound e fun a => 2 ^ d a) : Listed e fun a => Word (d a) :=
  .words hd small

@[ptime] theorem listed_places (hd : PTime e d) (small : PBound e fun a => 2 ^ d a) (hz : PTime e z) :
    Listed e fun a => Places (d a) (z a) :=
  .subtype (.finset (.fin hd) (by simpa only [Nat.card_fin] using small)) (by polytime)

@[ptime] theorem listed_position (hd : PTime e d) (small : PBound e fun a => 2 ^ d a) (hz : PTime e z)
    (ht : PTime e t) : Listed e fun a => Position m (d a) (z a) (t a) :=
  .prod (.fin ht) (listed_box (hd.subNat hz) (small.two_pow_of_le fun a => Nat.sub_le (d a) (z a)))

@[ptime] theorem ptime_interferenceRank (hd : PTime e d) (small : PBound e fun a => 2 ^ d a) (hs : PTime e s)
    (ht : PTime e t) : PTime e fun a => interferenceRank M (d a) (s a) (t a) := by
  polytime

@[ptime] theorem ptime_grade {j : ∀ a, Cell Q (D a)} (hD : PTime e D) (hj : PTime e j) :
    PTime e fun a => grade (j a) := by
  polytime

@[ptime] theorem ptime_classOf {j : ∀ a, Cell Q (D a)} (hD : PTime e D) (hj : PTime e j) :
    PTime e fun a => classOf (j a) := by
  polytime

@[ptime] theorem ptime_ofGrade {τ : ∀ a, Grade Q (D a)} (hD : PTime e D) (small : PBound e fun a => 2 ^ D a)
    (hτ : PTime e τ) : PTime e fun a => ofGrade (τ a) := by
  polytime

/-! ## Matrices -/

variable {J S T P G I : α → Type} [∀ a, Fintype (J a)] [∀ a, Coded (J a)] [∀ a, Fintype (S a)] [∀ a, Coded (S a)]
  [∀ a, Fintype (T a)] [∀ a, Coded (T a)] [∀ a, Fintype (P a)] [∀ a, Coded (P a)]
  [∀ a, Fintype (G a)] [∀ a, Coded (G a)] [∀ a, Fintype (I a)] [∀ a, Coded (I a)]

omit [Field F] [Fintype F] in
@[ptime] theorem ptime_lefts {f : ∀ a, J a → Operator F (S a) (T a)} (hJ : Listed e J) (hf : PTime e f) :
    PTime e fun a => lefts (f a) := by
  unfold lefts
  polytime

omit [Field F] [Fintype F] in
@[ptime] theorem ptime_rights {f : ∀ a, J a → Operator F (S a) (T a)} (hJ : Listed e J) (hT : Listed e T)
    (hf : PTime e f) : PTime e fun a => rights (f a) := by
  unfold rights
  polytime

@[ptime] theorem ptime_sixCopies {X : ∀ a, Matrix (S a) (S a) F} (hS : Listed e S) (hX : PTime e X) :
    PTime e fun a => sixCopies (X a) :=
  .kronecker (.const F) (.const (Fin 6)) hS (.const (1 : Matrix (Fin 6) (Fin 6) F)) hX

@[ptime] theorem ptime_contribution {name : ∀ a, J a → Word (d a)} {j : ∀ a, J a} {keys : ∀ a, Finset (J a)}
    {A : ∀ a, J a → Fin 6 → Matrix (T a) (S a) F} (hd : PTime e d) (small : PBound e fun a => 2 ^ d a) (hS : Listed e S)
    (hT : Listed e T) (h_name : PTime e name) (hj : PTime e j) (h_keys : PTime e keys) (hA : PTime e A) :
    PTime e fun a => contribution (name a) M (j a) (keys a) (A a) := by
  polytime

@[ptime] theorem ptime_leftOfClasses {A : ∀ a, Cell Q (D a) → Matrix (P a × G a) (I a) F} (hD : PTime e D)
    (small : PBound e fun a => 2 ^ D a) (hP : Listed e P) (hG : Listed e G) (hI : Listed e I) (hA : PTime e A) :
    PTime e fun a => leftOfClasses (A a) := by
  polytime

@[ptime] theorem ptime_rightOfClasses {B : ∀ a, Cell Q (D a) → Matrix (I a) (P a × G a) F} (hD : PTime e D)
    (small : PBound e fun a => 2 ^ D a) (hP : Listed e P) (hG : Listed e G) (hI : Listed e I) (hB : PTime e B) :
    PTime e fun a => rightOfClasses (B a) := by
  polytime

@[ptime] theorem ptime_crossTerms {A : ∀ a, Cell Q (D a) → Matrix (P a) (I a) F}
    {B : ∀ a, Cell Q (D a) → Matrix (I a) (P a) F} {j : ∀ a, Cell Q (D a)} (hD : PTime e D)
    (small : PBound e fun a => 2 ^ D a) (hP : Listed e P) (hA : PTime e A) (hB : PTime e B) (hj : PTime e j) :
    PTime e fun a => crossTerms (A a) (B a) (j a) := by
  polytime

/-- Gaussian elimination writes a matrix of rank at most `h` as a product with inner dimension `h`. -/
theorem exists_factoring {R C : ℕ → Type} [∀ n, Fintype (R n)] [∀ n, Coded (R n)] [∀ n, Fintype (C n)]
    [∀ n, Coded (C n)] {h : ℕ → ℕ} (hR : Listed enc R) (hC : Listed enc C) (hh : PTime enc h) :
    ∃ (tall : ∀ n, Matrix (R n) (C n) F → Matrix (R n) (Fin (h n)) F)
      (wide : ∀ n, Matrix (R n) (C n) F → Matrix (Fin (h n)) (C n) F),
      PTime (ext enc fun n => Matrix (R n) (C n) F) (fun p => tall p.1 p.2) ∧
      PTime (ext enc fun n => Matrix (R n) (C n) F) (fun p => wide p.1 p.2) ∧
      ∀ n N, N.rank ≤ h n → tall n N * wide n N = N := by
  obtain ⟨tall, wide, fast_tall, fast_wide, product⟩ :=
    PTime.exists_factorization (e := ext enc fun n => Matrix (R n) (C n) F) (μ := fun p => Fin (h p.1))
      (A := fun p => if p.2.rank ≤ h p.1 then p.2 else 0) (.const F) (by polytime) (by polytime) (by polytime)
      fun p => by split_ifs <;> simp [*]
  exact ⟨fun n N => tall ⟨n, N⟩, fun n N => wide ⟨n, N⟩, fast_tall, fast_wide,
    fun n N low => (product ⟨n, N⟩).trans (ite_eq_left low)⟩

end OilAndVinegar.Mosaic
