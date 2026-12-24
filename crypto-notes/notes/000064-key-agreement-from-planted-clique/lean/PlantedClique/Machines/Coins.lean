import PlantedClique.Machines.Scripts

/-!
# Tossing all coins in advance

An efficient party needs only polynomially many fair coins. It can toss them before the conversation starts, one batch
for each round, and from then on it follows a script. Its probabilities are then rounded, but by exponentially little.
-/

noncomputable section

namespace PlantedClique.Machines

open Complexity Cryptography Function

/-! ## A random script -/

section

variable {I S T X Y ι C : Type} {A : Party I S Unit X} {B : Party I T Unit Y} {R : ℕ} {ε ε' : ℝ}

/-- A party that follows a random script behaves like `A` for `R` rounds, within `ε`, whoever it talks to. -/
def Imitates (ε : ℝ) (R : ℕ) (scripts : Law (Script I S X)) (A : Party I S Unit X) : Prop :=
  ∀ (T Y : Type) (B : Party I T Unit Y),
    Close ε (scripts.bind fun script => converse script.party B R () ()) (converse A B R () ())

theorem Imitates.mono {scripts : Law (Script I S X)} (h : Imitates ε R scripts A) (le : ε ≤ ε') :
    Imitates ε' R scripts A := fun T Y B => (h T Y B).mono le

/-- If both parties are replaced by random scripts, one after the other, then the two errors add up. -/
theorem Imitates.play {hers : Law (Script I S X)} {his : Law (Script I T Y)} (alice : Imitates ε R hers A)
    (bob : Imitates ε R his B) :
    Close (ε + ε) (hers.bind fun a => his.map fun b => a.play b R) (converse A B R () ()) := by
  have given (a : Script I S X) : Close ε (his.map fun b => a.play b R) (converse a.party B R () ()) := by
    have swapped := (bob _ _ a.party).map fun (τ, y, x) => (τ.swap, x, y)
    simp only [Law.bind_map, ← converse_swap] at swapped
    simp only [Script.converse_party] at swapped
    exact swapped
  exact (Close.bind hers given).trans (alice _ _ B)

/-- The script of the party `A`, if its draw in round `t` and state `s` is fixed to be `draw t s`. -/
def Party.script (A : Party I S Unit X) (draw : ℕ → S → S × (I → Bool)) : Script I S X where
  start := A.start ()
  say t s := (draw t s).2
  next t s := A.hear t (draw t s).1
  output := A.output

/-- The last `R` rounds do not depend on the draws for the earlier ones. -/
private theorem talk_script_congr {draw draw' : ℕ → S → S × (I → Bool)} (same : ∀ t < R, draw t = draw' t)
    (B : Strategy I T) : talk (A.script draw).party.toStrategy B R = talk (A.script draw').party.toStrategy B R := by
  induction R with
  | zero => rfl
  | succ R ih =>
    funext x y
    simp only [talk, ih fun t lt => same t (by omega)]
    simp only [Party.script, Script.party, same R R.lt_succ_self]

/-- Suppose that `g` imitates each draw of `A` within `ε`, from a fresh batch of coins. If the party has tossed a table
of batches in advance, with a different `slot` for each round, then it imitates `R` rounds within `R ε`. -/
theorem imitates_of_draws [Finite ι] (g : ℕ → S → C → S × (I → Bool)) (batch : Law C) (slot : ℕ → ι)
    (close : ∀ t < R, ∀ s, Close ε (batch.map (g t s)) (A.speak t s)) (fresh : ∀ t < R, ∀ u < t, slot u ≠ slot t) :
    Imitates (R * ε) R ((batch.iid ι).map fun table => A.script fun t s => g t s (table (slot t))) A := by
  classical
  intro T Y B
  let follow (table : ι → C) := (A.script fun t s => g t s (table (slot t))).party.toStrategy
  suffices rounds : ∀ x y, Close (R * ε) ((batch.iid ι).bind fun table => talk (follow table) B.toStrategy R x y)
      (talk A.toStrategy B.toStrategy R x y) from
    ((rounds (A.start ()) (B.start ())).map fun (τ, x, y) => (τ, A.output x, B.output y) :)
  induction R with
  | zero => exact fun x y => .of_eq (Law.bind_const ..) (by simp)
  | succ R ih =>
    intro x y
    replace ih := ih (fun t lt => close t (by omega)) fun t lt => fresh t (by omega)
    -- No later round uses the batch of this round, so that batch may as well be tossed afresh.
    have unused (table : ι → C) (c : C) :
        talk (follow (update table (slot R) c)) B.toStrategy R = talk (follow table) B.toStrategy R :=
      talk_script_congr (fun t lt => by rw [update_of_ne (fresh R R.lt_succ_self t lt)]) _
    have afresh : ((batch.iid ι).bind fun table => talk (follow table) B.toStrategy (R + 1) x y) =
        (batch.map (g R x)).bind fun (x, a) => (B.speak R y).bind fun (y, b) =>
          ((batch.iid ι).bind fun table => talk (follow table) B.toStrategy R (A.hear R x b) (B.hear R y a)).map
            fun (τ, states) => (τ.record R a b, states) := Law.ext' fun φ => by
      rw [Law.ex_bind, Law.ex_pi_update _ (slot R), Law.ex_comm]
      simp only [talk, unused]
      simp only [follow, Party.script, Script.party, update_self]
      exact batch.ex_congr fun c => (batch.iid ι).ex_comm (B.speak R y) _
    -- Now the draw of this round errs by ε, and the later rounds by R ε.
    rw [afresh, Nat.cast_succ, add_one_mul, add_comm _ ε]
    exact (close R R.lt_succ_self x).bind_bind fun _ => .bind _ fun _ => (ih _ _).map _

end

/-! ## An efficient random script -/

variable {α : Type} {e : α → Tree} {R k coins more : α → ℕ} {I S T X Y : α → Type} [∀ a, Coded (I a)]
  [∀ a, Finite (I a)] [∀ a, Coded (S a)] [∀ a, Coded (T a)] [∀ a, Coded (X a)] [∀ a, Coded (Y a)]
  {A : ∀ a, Party (I a) (S a) Unit (X a)} {B : ∀ a, Party (I a) (T a) Unit (Y a)}

/-- A machine that is given `a` and a string `ρ` of coins can follow the script `script a ρ` in polynomial time. -/
abbrev EfficientFromCoins (e : α → Tree) (script : ∀ a, Str (coins a) → Script (I a) (S a) (X a)) : Prop :=
  Script.Efficient (ext e fun a => Str (coins a)) fun p => script p.1 p.2

/-- An efficient party is imitated within `2⁻ᵏ` by an efficient script with polynomially many coins. -/
theorem Party.Efficient.exists_script (h : Party.Efficient e A) (hR : PTime e R) (hk : PTime e k) :
    ∃ (coins : α → ℕ) (script : ∀ a, Str (coins a) → Script (I a) (S a) (X a)),
      PTime e coins ∧ EfficientFromCoins e script ∧ ∀ a, Imitates (1 / 2 ^ k a) (R a) (law (script a)) (A a) := by
  cases h
  -- Since the states are short, some `c` coins are enough for any draw, to a precision of `R + k` digits.
  have speak : PApprox (ext e fun a => Fin (R a + 1) × S a) fun p => (A p.1).speak p.2.1.val p.2.2 := by ptime
  obtain ⟨rounded, samplable, close⟩ := speak.exists_sample (k := fun p => R p.1 + k p.1) (by ptime)
  obtain ⟨c, g, hc, hg, draws⟩ := PSample.common (f := fun a s => rounded ⟨a, s⟩) samplable (by ptime)
  -- The party arranges its coins in a table, with `c` of them for each round.
  obtain ⟨coins, table, hcoins, htable, fair⟩ : PSample e fun a => (unif (Str (c a))).iid (Fin (R a + 1)) := by ptime
  let slot (a : α) (t : ℕ) : Fin (R a + 1) := ⟨min t (R a), by omega⟩
  refine ⟨coins, fun a ρ => (A a).script fun t s => g a (slot a t, s) (table a ρ (slot a t)), hcoins, ?_, fun a => ?_⟩
  · unfold Party.script slot
    constructor <;> ptime
  -- The errors of the `R` rounds add up to at most `2⁻ᵏ`.
  have each (t) (lt : t < R a) (s) : Close (1 / 2 ^ (R a + k a)) (law (g a (slot a t, s))) ((A a).speak t s) := by
    simpa only [draws, slot, min_eq_left lt.le] using close ⟨a, slot a t, s⟩
  have fresh (t) (lt : t < R a) (u) (later : u < t) : slot a u ≠ slot a t := by
    simp only [slot, ne_eq, Fin.mk.injEq]
    omega
  have imitates := imitates_of_draws (A := A a) (fun t s => g a (slot a t, s)) (unif (Str (c a))) (slot a) each fresh
  rw [show Law.iid _ _ = _ from fair a] at imitates
  refine imitates.mono ?_
  calc (R a * (1 / 2 ^ (R a + k a)) : ℝ) ≤ 2 ^ R a * (1 / 2 ^ (R a + k a)) := by
        gcongr; exact_mod_cast Nat.lt_two_pow_self.le
    _ = 1 / 2 ^ k a := by field

/-- A party may toss more coins than it uses. -/
theorem EfficientFromCoins.exists_more_coins {script : ∀ a, Str (coins a) → Script (I a) (S a) (X a)}
    (h : EfficientFromCoins e script) (hcoins : PTime e coins) (le : ∀ a, coins a ≤ more a) :
    ∃ script' : ∀ a, Str (more a) → Script (I a) (S a) (X a),
      EfficientFromCoins e script' ∧ ∀ a, law (script' a) = law (script a) :=
  let used (a : α) (ρ : Str (more a)) : Str (coins a) := fun i => ρ (i.castLE (le a))
  have uniform (a : α) : law (used a) = unif _ := law_coordinates (Fin.castLE_injective (le a))
  have efficient := h.pull (e' := ext e fun a => Str (more a)) (fun ⟨a, ρ⟩ => ⟨a, used a ρ⟩) (by unfold used; ptree)
  ⟨fun a ρ => script a (used a ρ), efficient, fun a => law_comp (uniform a) _⟩

/-- **Both parties can toss their coins in advance,** and toss the same number. -/
theorem exists_scripts (hA : Party.Efficient e A) (hB : Party.Efficient e B) (hR : PTime e R) (hk : PTime e k) :
    ∃ (coins : α → ℕ) (hers : ∀ a, Str (coins a) → Script (I a) (S a) (X a))
      (his : ∀ a, Str (coins a) → Script (I a) (T a) (Y a)),
      PTime e coins ∧ EfficientFromCoins e hers ∧ EfficientFromCoins e his ∧
      ∀ a, Close (1 / 2 ^ k a) ((unif _).bind fun ρ => (unif _).map fun σ => (hers a ρ).play (his a σ) (R a))
        (converse (A a) (B a) (R a) () ()) := by
  obtain ⟨c, _, hc, efficient, alice⟩ := hA.exists_script hR hk.succ
  obtain ⟨c', _, hc', efficient', bob⟩ := hB.exists_script hR hk.succ
  obtain ⟨hers, efficient, same⟩ := efficient.exists_more_coins hc fun a => Nat.le_add_right (c a) (c' a)
  obtain ⟨his, efficient', same'⟩ := efficient'.exists_more_coins hc' fun a => Nat.le_add_left (c' a) (c a)
  refine ⟨_, hers, his, by ptime, efficient, efficient', fun a => ?_⟩
  have both := (alice a).play (bob a)
  rwa [← same, ← same', pow_succ, ← div_div, add_halves] at both

end PlantedClique.Machines
