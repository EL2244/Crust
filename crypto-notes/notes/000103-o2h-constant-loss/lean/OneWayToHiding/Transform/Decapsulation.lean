import OneWayToHiding.Statements
import OneWayToHiding.Transform.Hashes

/-! # Step 1: decapsulation without the secret key

In the real game we may take H to be the programmed function. It differs from the ideal one only on a set that the attacker
cannot know, so by Corollary 12.8 she hardly notices the change. This is where the term ε₀ comes from. -/

noncomputable section
namespace OneWayToHiding
open Shared.Quantum RandomFunctions
open scoped Classical
variable {a b : ℕ} {A : Attacker a b}

/-- A set that is drawn after her initial state and the extractor's oracles have been fixed is unpredictable. -/
theorem Unpredictable.of_fixed {Ω : Type} {ρ : Law Ω} {f : Ω → Setting A} {p : ℝ} (view)
    (fixed : ∀ ω, ((f ω).start, (f ω).O, (f ω).side) = view) (rare : ∀ x, (ρ.pr fun ω => x ∈ (f ω).S) ≤ p) :
    Unpredictable (ρ.map f) p := fun x view' => by
  simp only [Law.pr_map, fixed]
  by_cases h : view = view' <;> simp [h, rare x]

theorem Unpredictable.mixture {Ω : Type} {ρ : Law Ω} {f : Ω → Law (Setting A)} {p : ℝ} (h : ∀ ω, Unpredictable (f ω) p) :
    Unpredictable (ρ.bind f) p := fun x view => by
  rw [Law.pr_bind, Law.pr_bind, ← Law.ex_const_mul]; exact ρ.ex_mono fun ω => h ω x view

namespace Scheme
variable (P : Scheme) (k : P.PK × P.SK)

/-- The correctness error δ(pk, sk) of one key pair. -/
def keyError : ℝ := ⨆ m, (unif P.R).pr fun r => P.dec k.2 (P.enc k.1 m r) ≠ some m

theorem le_keyError (m : P.M) : ((unif P.R).pr fun r => P.dec k.2 (P.enc k.1 m r) ≠ some m) ≤ P.keyError k :=
  le_ciSup (Finite.bddAbove_range fun m => (unif P.R).pr fun r => P.dec k.2 (P.enc k.1 m r) ≠ some m) m

theorem keyError_nonneg : 0 ≤ P.keyError k := Real.iSup_nonneg fun _ => Law.pr_nonneg ..

/-- The randomness `r` is good for `m` if it lets `m` be decrypted. We ask nothing of the challenge message. -/
def Good (secret m : P.M) (r : P.R) : Prop := m = secret ∨ P.dec k.2 (P.enc k.1 m r) = some m

end Scheme

variable {P : Scheme} {T : Transform P}

/-- The inputs of H at which the two games may differ: messages with bad randomness, and the seed. -/
def Transform.Exposed (T : Transform P) (k : P.PK × P.SK) (secret : P.M) (trial : P.M → P.R) (seed : T.Seed) (x : T.Point) : Prop :=
  (∃ m, T.message x = some m ∧ ¬P.Good k secret m (trial m)) ∨ ∃ c, x = T.reject seed c

theorem Transform.pr_exposed_le (T : Transform P) (k : P.PK × P.SK) (secret : P.M) (x : T.Point) :
    (((unif (P.M → P.R)).prod (unif T.Seed)).pr fun ω => T.Exposed k secret ω.1 ω.2 x) ≤ P.keyError k + 1 / Nat.card T.Seed := by
  refine (Law.pr_or_le ..).trans (add_le_add ?_ ?_)
  · rw [Law.pr_prod']
    refine Law.ex_le_const _ fun _ => ?_
    rcases T.message x with _ | m
    · simpa using P.keyError_nonneg k
    · refine le_trans ?_ (P.le_keyError k m)
      rw [unif_fun, ← Law.pr_pi_apply (fun _ : P.M => unif P.R) m]
      exact Law.pr_mono _ fun trial ⟨m', e, bad⟩ right => by cases e; exact bad (.inr right)
  · rw [Law.pr_prod]
    refine Law.ex_le_const _ fun _ => ?_
    by_cases h : ∃ seed c, x = T.reject seed c
    · obtain ⟨seed, c, rfl⟩ := h
      rw [← mass_unif' seed]
      exact Law.pr_mono _ fun _ ⟨_, e⟩ => (T.reject_injective _ _ _ _ e).1.symm
    · exact (Law.pr_eq_zero _ (not_exists.1 h)).trans_le (by positivity)

namespace Attack
variable (X : Attack A T) (real : Bool)

theorem hashOracle_congr {G G' : P.M → P.R} {H H' : T.Point → T.K} {z : Bits a}
    (sameG : ∀ m, T.message (X.hash.read z) = some m → G m = G' m) (sameH : H (X.hash.read z) = H' (X.hash.read z)) :
    X.hashOracle G H z = X.hashOracle G' H' z := by
  simp only [hashOracle, Encoding.oracle, sameH, Option.map_congr sameG]

/-- The probability that she accepts, once everything has been drawn. Decapsulation queries are answered by `D`. -/
def outcome (pk : P.PK) (secret : P.M) (uniformKey : T.K) (G : P.M → P.R) (H : T.Point → T.K) (D : P.C → T.K) : ℝ :=
  let c := P.enc pk secret (G secret)
  A.accepts (X.start pk c (if real then H (T.accept secret c) else uniformKey)) (X.hashOracle G H) (X.decapsOracle c D)

/-- The real game for one key pair. -/
def realGame (k : P.PK × P.SK) : ℝ :=
  (unif T.Seed).ex fun seed => (unif (P.M → P.R)).ex fun G => (unif (T.Point → T.K)).ex fun H =>
  (unif P.M).ex fun secret => (unif T.K).ex fun key => X.outcome real k.1 secret key G H (T.decaps G H k.1 k.2 seed)

/-- The paper's Game′, which has no secret key. -/
def idealGame (pk : P.PK) : ℝ :=
  (unif P.M).ex fun secret => (unif (P.M → P.R)).ex fun G => (unif (T.Point → T.K)).ex fun H =>
  (unif (P.C → T.K)).ex fun F => (unif T.K).ex fun key => X.outcome real pk secret key G (T.idealHash G H F pk secret) F

theorem realGame_eq (k : P.PK × P.SK) : X.realGame real k =
    (unif P.M).ex fun secret => (unif (P.M → P.R)).ex fun G => (unif (T.Point → T.K)).ex fun H =>
    (unif (P.C → T.K)).ex fun F => (unif T.K).ex fun key => (unif T.Seed).ex fun seed =>
      X.outcome real k.1 secret key G (T.programmedHash G H F k.1 k.2 seed secret) F := by
  simp only [realGame, ex_outward (unif T.Seed)]
  refine Law.ex_congr _ fun seed => ?_
  simp only [ex_outward (unif P.M)]
  refine Law.ex_congr _ fun secret => Law.ex_congr _ fun G => (T.ex_programmedHash G k.1 k.2 seed secret _).trans ?_
  refine Law.ex_congr _ fun H => Law.ex_congr _ fun F => Law.ex_congr _ fun key => ?_
  refine congrArg (fun D => A.accepts _ _ (X.decaps.oracle D)) (funext fun c => ?_)
  by_cases h : c = P.enc k.1 secret (G secret)
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [T.decaps_programmedHash _ _ _ _ _ _ _ h]

/-- **Step 1.** -/
theorem realGame_close (sparse : UnpredictableSet) {d : ℕ} (depth : A.circuit.HasQueryDepth d) (k : P.PK × P.SK) :
    |X.realGame real k - X.idealGame real k.1| ≤ 8 * d * A.circuit.queries * (P.keyError k + 1 / Nat.card T.Seed) := by
  -- Fix a function G with only good values, and all else but the seed and the places where G is spoilt.
  rw [realGame_eq]
  refine Law.abs_ex_sub_le_const _ fun secret => abs_ex_sub_le_of_spoil (P.Good k secret) fun G good => ?_
  simp only [ex_outward (unif (T.Point → T.K))]
  refine Law.abs_ex_sub_le_const _ fun H => ?_
  simp only [ex_outward (unif (P.C → T.K))]
  refine Law.abs_ex_sub_le_const _ fun F => ?_
  simp only [ex_outward (unif T.K)]
  refine Law.abs_ex_sub_le_const _ fun key => ?_
  let c := P.enc k.1 secret (G secret)
  let setting (ω : (P.M → P.R) × T.Seed) : Setting A :=
    let spoilt := spoil (P.Good k secret) G ω.1
    { start := X.start k.1 c (if real then H (T.accept secret c) else key)
      start_isState := X.start_isState ..
      side := X.decapsOracle c F
      S := {z | T.Exposed k secret ω.1 ω.2 (X.hash.read z)}
      O := X.hashOracle G (T.idealHash G H F k.1 secret)
      O₀ := X.hashOracle spoilt (T.programmedHash spoilt H F k.1 k.2 ω.2 secret)
      O₁ := X.hashOracle spoilt (T.idealHash spoilt H F k.1 secret)
      agree := fun z outside => by
        have fine (m) (hm : T.message (X.hash.read z) = some m) : P.Good k secret m (ω.1 m) :=
          by_contra fun bad => outside (.inl ⟨m, hm, bad⟩)
        have sameG (m) (hm : T.message (X.hash.read z) = some m) : spoilt m = G m := ite_eq_left (fine m hm)
        have sameH := T.idealHash_congr H F k.1 secret sameG
        have programmed := T.programmedHash_eq_idealHash spoilt H F k.1 k.2 ω.2 secret (fun c e => outside (.inr ⟨c, e⟩))
          fun m hm => sameG m hm ▸ good m _ (fine m hm)
        exact ⟨X.hashOracle_congr sameG (programmed.trans sameH), X.hashOracle_congr sameG sameH⟩ }
  have unknown : Unpredictable (((unif (P.M → P.R)).prod (unif T.Seed)).map setting) (P.keyError k + 1 / Nat.card T.Seed) :=
    .of_fixed (X.start k.1 c (if real then H (T.accept secret c) else key), X.hashOracle G (T.idealHash G H F k.1 secret),
      X.decapsOracle c F) (fun _ => rfl) fun z => T.pr_exposed_le k secret (X.hash.read z)
  refine le_trans (le_of_eq ?_) ((Law.abs_ex_le ..).trans (sparse a b A d depth _ _ unknown))
  have kept (trial) : spoil (P.Good k secret) G trial secret = G secret := ite_eq_left (.inl rfl)
  simp only [outcome, T.programmedHash_challenge, T.idealHash_challenge]
  simp only [kept, Law.ex_sub, Law.ex_map, Law.ex_prod, setting, c, Law.ex_const]

end Attack
end OneWayToHiding
