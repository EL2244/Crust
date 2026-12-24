import Shared.Complexity.Definitions.Bits
import Shared.Cryptography.Ideal.Presampling
import Shared.Cryptography.Ideal.RandomOracle

/-!
# An ideal key exchange

The paper starts from random trapdoor permutations. A key exchange made of random *functions* serves the same purpose and is
easier to analyse. Each party's secret has a random public value, and each pair of public values has a random key, which the
oracle gives only to the holder of one of the two secrets.

As in Lemma 10.1, an attacker gains little in one trial even when it knows many values of the oracle. So it rarely wins many
trials in a row, and the oracles against which it does well are exponentially rare.
-/

noncomputable section
namespace PerfectCorrectness.Separation
open Complexity Cryptography Function

/-! ## Uniform choices -/

section Uniform
variable {Ξ Z Q R : Type} [Finite Ξ] [Nonempty Ξ] [Finite Z] [Nonempty Z] {δ : ℝ}

theorem pr_le_of_fixing_fst {E : Ξ × Z → Prop} (h : ∀ ξ, ((unif Z).pr fun z => E (ξ, z)) ≤ δ) : (unif _).pr E ≤ δ :=
  (pr_unif_prod E).trans_le (Law.ex_le_const _ h)

theorem pr_le_of_fixing_snd {E : Z × Ξ → Prop} (h : ∀ ξ, ((unif Z).pr fun z => E (z, ξ)) ≤ δ) : (unif _).pr E ≤ δ := by
  rw [← unif_prod_unif, Law.pr_prod']
  exact Law.ex_le_const _ h

theorem pr_mem_list_le {f : Z → Q} (inj : Injective f) {l : List Q} {n : ℕ} (short : l.length ≤ n) :
    ((unif Z).pr fun z => f z ∈ l) ≤ n / Nat.card Z := by
  classical
  rw [pr_unif']
  have few := Nat.card_le_card_of_injective (fun z : {z // f z ∈ l} => (⟨f z, List.mem_toFinset.2 z.2⟩ : l.toFinset))
    fun z z' h => Subtype.ext (inj (congrArg Subtype.val h))
  rw [Nat.card_eq_fintype_card (α := l.toFinset), Fintype.card_coe] at few
  gcongr
  exact few.trans (l.toFinset_card_le.trans short)

/-- The value of a random oracle at a point `q ξ` may be drawn afresh, unless it is among the known values `τ`. -/
theorem ex_pr_le_resampled [Finite Q] [DecidableEq Q] [Finite R] [Nonempty R] {τ : List (Q × R)}
    (possible : Possible (randomOracle Q R) τ) (q : Ξ → Q) (new : ((unif Ξ).pr fun ξ => q ξ ∈ τ.map Prod.fst) ≤ δ)
    (E : Ξ → (Q → R) → Prop) :
    ((unif Ξ).ex fun ξ => (given (randomOracle Q R) τ).pr (E ξ)) ≤
      δ + (unif (R × Ξ)).ex fun ξ => (given (randomOracle Q R) τ).pr fun H => E ξ.2 (update H (q ξ.2) ξ.1) := by
  refine le_trans ?_ (add_le_add new le_rfl)
  rw [ex_unif_pair, Law.ex_comm (unif R), Law.pr_eq (unif Ξ), ← Law.ex_add]
  refine Law.ex_mono _ fun ξ => ?_
  split_ifs with known
  · exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_right (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _))
  rw [randomOracle, unif_fun] at possible ⊢
  obtain ⟨H₀, support, agrees⟩ := possible
  simp only [given_pi support agrees, Law.pr_map, zero_add]
  rw [Law.pr, Law.ex_pi_update _ (q ξ), Law.ex_comm]
  refine Law.ex_mono _ fun v => Law.pr_mono _ fun H => (congrArg (E ξ) (funext fun x => ?_)).mp
  by_cases h : x = q ξ
  · rw [h, ite_eq_right known, update_self, update_self]
  · rw [update_of_ne h, update_of_ne h]

end Uniform

/-! ## The oracle and the game -/

/-- The random tables: a public value for each party and secret, and a key for each pair of public values. One random
function holds both, so half of each of its values goes unused. -/
abbrev Tables (Sec Pub : Type) : Type := Bool × Sec ⊕ Pub × Pub → Pub × F2

/-- A party shows its side, its secret and the other's public value. It gets its own public value and the key. -/
abbrev Interface (Sec Pub : Type) : Type := Bool × Sec × Pub → Pub × F2

variable {Sec Pub : Type}

/-- The ideal key exchange. -/
def exchange (H : Tables Sec Pub) : Interface Sec Pub := fun (side, secret, other) =>
  let own := (H (.inl (side, secret))).1
  (own, (H (.inr (if side then (other, own) else (own, other)))).2)

theorem hasQueries_exchange (x : Bool × Sec × Pub) : HasQueries (exchange · x) 2 := by
  obtain ⟨side, secret, other⟩ := x
  have ask (y) : HasQueries (fun H : Tables Sec Pub => H y) 1 := .query y
  exact (ask (.inl (side, secret))).bind fun v =>
    (ask (.inr (if side then (other, v.1) else (v.1, other)))).map fun w => (v.1, w.2)

variable [Zero Pub]

/-- The public values of two parties with the secrets `p`. -/
def Interface.seen (I : Interface Sec Pub) (p : Sec × Sec) : Pub × Pub := ((I (false, p.1, 0)).1, (I (true, p.2, 0)).1)

/-- The key of the second party. -/
def Interface.key (I : Interface Sec Pub) (p : Sec × Sec) : F2 := (I (true, p.2, (I.seen p).1)).2

/-- The attacker `D` finds the key from the public values. -/
def Guesses (D : Pub × Pub → Interface Sec Pub → F2) (p : Sec × Sec) (H : Tables Sec Pub) : Prop :=
  D ((exchange H).seen p) (exchange H) = (exchange H).key p

theorem hasQueries_guesses {D : Pub × Pub → Interface Sec Pub → F2} {q : ℕ} (few : ∀ y, HasQueries (D y) q) (p : Sec × Sec) :
    HasQueries (Guesses D p) ((q + 3) * 2) := by
  have seen : HasQueries (fun I : Interface Sec Pub => I.seen p) (1 + 1) :=
    ((HasQueries.query _).map Prod.fst).pair ((HasQueries.query _).map Prod.fst)
  have game := seen.bind (g := fun y I => D y I = (I (true, p.2, y.1)).2) fun y =>
    ((few y).pair (.query (true, p.2, y.1))).map fun r => r.1 = r.2.2
  exact (game.comp hasQueries_exchange).mono (by omega)

/-! ## One trial -/

variable [Fintype Sec] [Nonempty Sec] [Finite Pub] [DecidableEq Sec] [DecidableEq Pub]
  {D : Pub × Pub → Interface Sec Pub → F2} {q : ℕ}

/-- The tables in which the secrets `p` have the public values `u` and `v`, and these have the key `w`. -/
def plant (H : Tables Sec Pub) (p : Sec × Sec) (u v w : Pub × F2) : Tables Sec Pub :=
  update (update (update H (.inr (u.1, v.1)) w) (.inl (true, p.2)) v) (.inl (false, p.1)) u

omit [Zero Pub] [Fintype Sec] [Nonempty Sec] [Finite Pub] in
/-- If the public values are new, then only the holders of the two secrets can see the change. -/
theorem exchange_plant {H : Tables Sec Pub} {p : Sec × Sec} {u v : Pub × F2} (w : Pub × F2)
    (hu : ∀ s, (H (.inl (false, s))).1 ≠ u.1) (hv : ∀ s, (H (.inl (true, s))).1 ≠ v.1) {x : Bool × Sec × Pub}
    (h₁ : x.2.1 ≠ p.1) (h₂ : x.2.1 ≠ p.2) : exchange (plant H p u v w) x = exchange H x := by
  obtain ⟨_ | _, s, other⟩ := x <;> simp [exchange, plant, show s ≠ p.1 from h₁, show s ≠ p.2 from h₂, hu s, hv s]

/-- An attacker rarely finds the key of an exchange that is planted at random. -/
theorem pr_guesses_plant_le (few : ∀ y, HasQueries (D y) q) (sparse : Nat.card Sec ^ 2 ≤ Nat.card Pub) (H : Tables Sec Pub) :
    ((unif ((Pub × F2) × (Pub × F2) × (Pub × F2) × Sec × Sec)).pr fun (w, v, u, p) =>
      Guesses D p (plant H p u v w)) ≤ 1 / 2 + 2 * (1 / Nat.card Sec) + 2 * (q / Nat.card Sec) := by
  choose A budget run using few
  let used (side : Bool) : List Pub := Finset.univ.toList.map fun s => (H (.inl (side, s))).1
  let tried (u v : Pub × F2) : List Sec := ((A (u.1, v.1)).asked (exchange H)).map (·.2.1)
  have old (side : Bool) : ((unif (Pub × F2)).pr fun u => u.1 ∈ used side) ≤ 1 / Nat.card Sec := by
    refine pr_le_of_fixing_snd fun _ => (pr_mem_list_le injective_id (n := Nat.card Sec) (by simp [used])).trans ?_
    rw [div_le_div_iff₀ (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_pos.2 Nat.card_pos), one_mul, ← sq]
    exact_mod_cast sparse
  have hit (u v) : ((unif Sec).pr fun s => s ∈ tried u v) ≤ q / Nat.card Sec :=
    pr_mem_list_le injective_id (by simpa [tried] using (budget _).length_le _)
  have luck (c : F2) : ((unif (Pub × F2)).pr fun w => w.2 = c) ≤ 1 / 2 :=
    pr_le_of_fixing_fst fun _ => (pr_unif_eq c).trans_le (by simp)
  rw [two_mul, two_mul]
  -- The attacker must guess the key by luck, or meet a public value that was already in use, or try one of the secrets.
  refine (Law.pr_mono _ (E' := fun ((w, v, u, p) : (Pub × F2) × (Pub × F2) × (Pub × F2) × Sec × Sec) =>
    (w.2 = D (u.1, v.1) (exchange H) ∨ u.1 ∈ used false ∨ v.1 ∈ used true) ∨
      p.1 ∈ tried u v ∨ p.2 ∈ tried u v) ?_).trans ?_
  · rintro ⟨w, v, u, p⟩ (wins : Guesses D p (plant H p u v w))
    by_contra! none
    obtain ⟨⟨wrong, hu, hv⟩, h₁, h₂⟩ := none
    have unseen : D (u.1, v.1) (exchange (plant H p u v w)) = D (u.1, v.1) (exchange H) := by
      rw [← run, ← run]
      exact QueryAlg.run_congr fun x hx => exchange_plant w (by simpa [used] using hu) (by simpa [used] using hv)
        (fun e => h₁ (List.mem_map.2 ⟨x, hx, e⟩)) fun e => h₂ (List.mem_map.2 ⟨x, hx, e⟩)
    have seen : (exchange (plant H p u v w)).seen p = (u.1, v.1) := by simp [Interface.seen, exchange, plant]
    have key : (exchange (plant H p u v w)).key p = w.2 := by rw [Interface.key, seen]; simp [exchange, plant]
    rw [Guesses, seen, key, unseen] at wins
    exact wrong wins.symm
  · repeat' refine (Law.pr_or_le _ _ _).trans (add_le_add ?_ ?_)
    · exact pr_le_of_fixing_snd fun ξ => luck (D (ξ.2.1.1, ξ.1.1) (exchange H))
    · exact pr_le_of_fixing_fst fun _ => pr_le_of_fixing_fst fun _ => pr_le_of_fixing_snd fun _ => old false
    · exact pr_le_of_fixing_fst fun _ => pr_le_of_fixing_snd fun _ => old true
    all_goals refine pr_le_of_fixing_fst fun _ => pr_le_of_fixing_fst fun v => pr_le_of_fixing_fst fun u => ?_
    exacts [pr_le_of_fixing_snd fun _ => hit u v, pr_le_of_fixing_fst fun _ => hit u v]

/-- Knowing `P` values of the tables helps little, since the exchange of a new trial is probably not among them. -/
theorem ex_pr_guesses_le (few : ∀ y, HasQueries (D y) q) (sparse : Nat.card Sec ^ 2 ≤ Nat.card Pub) {τ} {P : ℕ}
    (possible : Possible (unif (Tables Sec Pub)) τ) (short : τ.length ≤ P) :
    ((given (unif (Tables Sec Pub)) τ).ex fun H => (unif (Sec × Sec)).pr (Guesses D · H)) ≤
      1 / 2 + (3 * P + 2 * q + 2) / Nat.card Sec := by
  have known : (τ.map Prod.fst).length ≤ P := by simpa using short
  have secret (side : Bool) := pr_mem_list_le (Z := Sec) (f := fun s => .inl (side, s)) (by simp [Injective]) known
  have pair (y : Pub) : ((unif Pub).pr fun y' => .inr (y, y') ∈ τ.map Prod.fst) ≤ P / Nat.card Sec :=
    (pr_mem_list_le (f := fun y' => .inr (y, y')) (by simp [Injective]) known).trans <|
      div_le_div_of_nonneg_left P.cast_nonneg (Nat.cast_pos.2 Nat.card_pos)
        (Nat.cast_le.2 ((Nat.le_self_pow two_ne_zero _).trans sparse))
  -- Draw afresh, in turn, the first party's public value `u`, the second party's `v`, and their key.
  have first := ex_pr_le_resampled possible (fun p : Sec × Sec => .inl (false, p.1))
    (pr_le_of_fixing_snd fun _ => secret false) (Guesses D)
  have second := ex_pr_le_resampled possible (fun ((_, p) : (Pub × F2) × Sec × Sec) => .inl (true, p.2))
    (pr_le_of_fixing_fst fun _ => pr_le_of_fixing_fst fun _ => secret true)
    fun (u, p) H => Guesses D p (update H (.inl (false, p.1)) u)
  have third := ex_pr_le_resampled possible (fun ((v, u, _) : (Pub × F2) × (Pub × F2) × Sec × Sec) => .inr (u.1, v.1))
    (pr_le_of_fixing_snd fun ξ => pr_le_of_fixing_snd fun _ => pair ξ.1.1)
    fun (v, u, p) H => Guesses D p (update (update H (.inl (true, p.2)) v) (.inl (false, p.1)) u)
  have planted := (given (unif (Tables Sec Pub)) τ).ex_le_const (pr_guesses_plant_le few sparse)
  have swap {Ξ : Type} (μ : Law Ξ) (ν : Law (Tables Sec Pub)) (E : Ξ → Tables Sec Pub → Prop) :
    (ν.ex fun H => μ.pr fun ξ => E ξ H) = μ.ex fun ξ => ν.pr (E ξ) := Law.ex_comm ..
  rw [swap] at planted ⊢
  have total := first.trans <| add_le_add le_rfl <| second.trans <| add_le_add le_rfl <|
    third.trans <| add_le_add le_rfl planted
  exact total.trans_eq (by ring)

/-! ## Many trials -/

/-- A random variable whose moments are those of `1/2 + 1/E` very rarely exceeds `1/2 + 2/E`. -/
theorem pr_large_le_of_moment {α : Type} (μ : Law α) {φ : α → ℝ} (nonneg : ∀ a, 0 ≤ φ a) {E B : ℕ} (hE : 2 ≤ E)
    (moment : (μ.ex fun a => φ a ^ (E * B)) ≤ (1 / 2 + 1 / E) ^ (E * B)) :
    (μ.pr fun a => 1 / 2 + 2 / E < φ a) ≤ 1 / 2 ^ B := by
  have two : (2 : ℝ) ≤ E := by exact_mod_cast hE
  have small : (1 / E : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos two
  have pos : (0 : ℝ) < 1 / E := by positivity
  have ratio : (1 / 2 + 1 / E : ℝ) * (1 + 1 / E) ≤ 1 / 2 + 2 / E := by
    rw [← mul_one_div 2]
    linarith [mul_le_mul_of_nonneg_left small pos.le]
  have bernoulli : (2 : ℝ) ≤ (1 + 1 / E) ^ E :=
    le_trans (le_of_eq (by field_simp; norm_num)) (one_add_mul_le_pow (by linarith) E)
  calc _ ≤ μ.pr fun a => (1 / 2 + 2 / E) ^ (E * B) ≤ φ a ^ (E * B) :=
        μ.pr_mono fun a h => pow_le_pow_left₀ (by positivity) h.le _
    _ ≤ (1 / 2 + 1 / E) ^ (E * B) / (1 / 2 + 2 / E) ^ (E * B) :=
        (μ.pr_ge_le (fun a => pow_nonneg (nonneg a) _) (by positivity)).trans (by gcongr)
    _ ≤ 1 / 2 ^ B := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        calc _ ≤ (1 / 2 + 1 / E : ℝ) ^ (E * B) * ((1 + 1 / E) ^ E) ^ B := by gcongr
          _ ≤ _ := by rw [← pow_mul, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) ratio _

/-- For all but a fraction `2 ^ -B` of the tables, an attacker with `q` queries has an edge of at most `2 / q`. -/
theorem pr_good_guesser_le (few : ∀ y, HasQueries (D y) q) (sparse : Nat.card Sec ^ 2 ≤ Nat.card Pub) {B : ℕ} (hq : 3 ≤ q)
    (hB : 1 ≤ B) (large : 16 * q ^ 3 * B ≤ Nat.card Sec) :
    ((unif (Tables Sec Pub)).pr fun H => 1 / 2 + 2 / q < (unif (Sec × Sec)).pr (Guesses D · H)) ≤ 1 / 2 ^ B := by
  classical
  refine pr_large_le_of_moment _ (fun _ => Law.pr_nonneg _ _) (by omega) ?_
  have edge : ((3 * (q * B * (4 * q) : ℕ) + 2 * q + 2) / Nat.card Sec : ℝ) ≤ 1 / q := by
    rw [div_le_div_iff₀ (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_pos.2 (by omega)), one_mul]
    have : 4 * q ≤ q * B * (4 * q) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) hB)
    have : (3 * (q * B * (4 * q)) + 2 * q + 2) * q ≤ 4 * (q * B * (4 * q)) * q := Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast this.trans (le_trans (le_of_eq (by ring)) large)
  simpa only [decide_eq_true_eq] using ex_pr_pow_le (μ := unif (Tables Sec Pub)) (coins := unif (Sec × Sec))
    (ε := 1 / 2 + 1 / q) (P := q * B * (4 * q)) (k := q * B) (fun p => (hasQueries_guesses few p).map (decide ·))
    (fun τ short possible => by
      simpa only [decide_eq_true_eq] using (ex_pr_guesses_le few sparse possible short).trans (add_le_add le_rfl edge))
    (Nat.mul_le_mul (Nat.sub_le _ _) (by omega))

end PerfectCorrectness.Separation
