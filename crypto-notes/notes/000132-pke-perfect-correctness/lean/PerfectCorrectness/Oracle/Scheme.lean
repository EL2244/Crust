import PerfectCorrectness.Oracle.Layout
import PerfectCorrectness.Oracle.Time
import Shared.Cryptography.ExtraGates.Indist

/-!
# Encrypting with the key exchange of one level

The public key is the first party's public value. A ciphertext is the plaintext bit plus the key, followed by the second
party's public value. Changes to the oracle matter only to the few secrets that they mention.
-/

noncomputable section
namespace PerfectCorrectness.Separation
open Complexity Cryptography Oracle

variable {ℓ : ℕ} (I I' : Interface (Secret ℓ) (Public ℓ))

def scheme : Encryption (Public ℓ) (Secret ℓ) F2 (Str (64 * ℓ + 1)) where
  gen := law fun sk => ((I (false, sk, 0)).1, sk)
  enc pk x := law fun r => Fin.cons ((I (true, r, pk)).2 + x) (I (true, r, 0)).1
  dec sk c := some (c 0 - (I (false, sk, Fin.tail c)).2)

theorem view_scheme (x : F2) :
    ((scheme I).view fun _ => x) = law fun p => ((I.seen p).1, Fin.cons (I.key p + x) (I.seen p).2) := by
  rw [law_prod]
  rfl

/-! ## Changes to the oracle -/

/-- The probability that one of the two parties has a secret at which `I` and `I'` differ. -/
def damage : ℝ := (unif (Secret ℓ × Secret ℓ)).pr fun p =>
  (∃ y, I (false, p.1, y) ≠ I' (false, p.1, y)) ∨ ∃ y, I (true, p.2, y) ≠ I' (true, p.2, y)

theorem damage_le {B O : Oracle} {Δ : Finset (List Bool)} {k : ℕ} (few : Δ.card ≤ k)
    (covers : ∀ w, level w = ℓ → O w ≠ B w → w ∈ Δ) :
    damage (interface O ℓ) (interface B ℓ) ≤ 2 * (k / Nat.card (Secret ℓ)) := by
  have one (side : Bool) : ((unif (Secret ℓ)).pr fun s => ∃ y, interface O ℓ (side, s, y) ≠ interface B ℓ (side, s, y)) ≤
      k / Nat.card (Secret ℓ) := by
    refine le_trans (Law.pr_mono _ fun s ⟨y, differ⟩ => ?_)
      (pr_mem_list_le Function.injective_id (l := Δ.toList.map fun w => (parse ℓ w).2.1) (by simpa using few))
    by_contra unmentioned
    have same (forKey y) : O (question forKey (side, s, y)) = B (question forKey (side, s, y)) := by_contra fun ne =>
      unmentioned (List.mem_map.2 ⟨_, Finset.mem_toList.2 (covers _ (level_question ..) ne), by simp⟩)
    exact differ (by simp only [interface, same])
  rw [two_mul]
  exact (Law.pr_or_le ..).trans (add_le_add (pr_le_of_fixing_snd fun _ => one false) (pr_le_of_fixing_fst fun _ => one true))

/-- An undamaged exchange never fails. -/
theorem correct_scheme (H : Tables (Secret ℓ) (Public ℓ)) : (scheme I).Correct (damage I (exchange H)) := fun x => by
  rw [damage, pr_unif_prod]
  refine (unif (Secret ℓ)).ex_mono fun sk => (unif (Secret ℓ)).pr_mono fun r fails => ?_
  by_contra! same
  exact fails (by simp [scheme, same.1, same.2, exchange])

theorem close_view (x : F2) : Close (damage I I') ((scheme I).view fun _ => x) ((scheme I').view fun _ => x) := by
  rw [view_scheme, view_scheme]
  refine (close_map_map _ _ _).mono (Law.pr_mono _ fun p differ => ?_)
  by_contra! same
  exact differ (by simp only [Interface.seen, Interface.key, same.1, same.2])

/-! ## Secrecy -/

/-- If the key is hard to guess, then the plaintext is hidden. A distinguisher with the first bit of the ciphertext fixed
to a constant would guess the key. -/
theorem indist_view {gates : Cryptography.GateSet} {S : ℕ} {γ : ℝ} (hard : ∀ D, HasCircWith gates D (S + 1) →
    ((unif (Secret ℓ × Secret ℓ)).pr fun p => D (I.seen p) = I.key p) ≤ 1 / 2 + γ) :
    IndistWith gates S (2 * γ) ((scheme I).view fun _ => 0) ((scheme I).view fun _ => 1) := fun D circuit => by
  let wins (u v : F2) : ℝ := (unif _).pr fun p => D ((I.seen p).1, Fin.cons u (I.seen p).2) + v = I.key p
  have edge (u v : F2) : wins u v ≤ 1 / 2 + γ := hard (fun y => D (y.1, Fin.cons u y.2) + v)
    ((circuit.comp_proj (by fun_prop)).op (· + ·) (IsProj.with (s := 0) (.const v)))
  have gap (x : F2) : ((scheme I).view fun _ => x).pr (D · = 1) + 1 =
      ((scheme I).view fun _ => x + 1).pr (D · = 1) + (wins 0 (x + 1) + wins 1 x) := by
    rw [← (unif (Secret ℓ × Secret ℓ)).ex_const 1]
    simp only [view_scheme, law, Law.pr_map]
    simp only [wins, Law.pr_eq, ← Law.ex_add]
    refine Law.ex_congr _ fun p => ?_
    have table : ∀ (d : F2 → F2) (k x : F2), (if d (k + x) = 1 then 1 else 0) + 1 = (if d (k + (x + 1)) = 1 then 1 else 0) +
      ((if d 0 + (x + 1) = k then 1 else 0) + if d 1 + x = k then 1 else 0) := by decide
    exact_mod_cast table (fun u => D ((I.seen p).1, Fin.cons u (I.seen p).2)) (I.key p) x
  have zero := gap 0
  have one := gap 1
  rw [zero_add] at zero
  rw [CharTwo.add_self_eq_zero (1 : F2)] at one
  exact abs_le.2 ⟨by linarith [edge 0 0, edge 1 1], by linarith [edge 0 1, edge 1 0]⟩

/-! ## Running time -/

variable {O : Oracle}

section
variable {γ : Type} {e : γ → Tree} {ℓ : γ → ℕ} {s : ∀ c, Secret (ℓ c)} {y : ∀ c, Public (ℓ c)}

theorem ptime_level (hs : PTime e s) : PTime e ℓ := ((ptime_length hs).divNat (.const 32)).congr fun c => by omega

theorem computes_interface (side : Bool) (hs : PTime e s) (hy : PTime e y) :
    O.Computes e fun c => interface O (ℓ c) (side, s c, y c) := by
  have hℓ := ptime_level hs
  have bit {γ : Type} {e : γ → Tree} {w : γ → List Bool} (h : PTime e w) : O.Computes e fun c => F2.ofBool (O (w c)) :=
    (Computes.ask h).post fun _ => PTime.f2OfBool
  refine .pair (.table (by ptime) (bit ?_)) (bit ?_) <;> dsimp only [question, word] <;> ptime

theorem computes_public (side : Bool) (hs : PTime e s) : O.Computes e fun c => (interface O (ℓ c) (side, s c, 0)).1 :=
  have := ptime_level hs
  (computes_interface (y := fun _ => 0) side hs (by ptime)).post fun _ => PTime.fst

end

theorem efficient_gen {ℓ : ℕ → ℕ} : O.Efficient fun n (sk : Secret (ℓ n)) => ((interface O (ℓ n) (false, sk, 0)).1, sk) := by
  have sk : PTime (ext enc fun n => Secret (ℓ n)) fun p => p.2 := .var
  exact Computes.efficient ((computes_public false sk).pair (.of_ptime sk))

theorem efficient_enc {ℓ : ℕ → ℕ} : O.Efficient fun (p : Σ n, Public (ℓ n) × F2) (r : Secret (ℓ p.1)) =>
    (Fin.cons ((interface O _ (true, r, p.2.1)).2 + p.2.2) (interface O _ (true, r, 0)).1 : Str _) := by
  let e := ext enc fun p : Σ n, Public (ℓ n) × F2 => Secret (ℓ p.1)
  have r : PTime e fun p => p.2 := .var
  have input : PTime e fun p => p.1.2 := PTree.self.fst.snd
  have own := computes_public (O := O) true r
  have key := computes_interface (O := O) true r input.fst
  exact Computes.efficient <| (own.pair (key.pair (.of_ptime input.snd))).post fun _ h =>
    ((h.snd.fst.snd.pair h.snd.snd).finiteCases (f := fun _ (p : F2 × F2) => p.1 + p.2) fun _ => .const _).finCons h.fst

theorem efficient_dec {ℓ : ℕ → ℕ} : O.Efficient fun n => Function.uncurry (scheme (interface O (ℓ n))).dec := by
  have input : PTime (ext enc fun n => Secret (ℓ n) × Str (64 * ℓ n + 1)) fun p => p.2 := .var
  have key := computes_interface (O := O) false input.fst input.snd.finTail
  have first : PTime (ext enc fun n => Secret (ℓ n) × Str (64 * ℓ n + 1)) fun p => p.2.2 0 := by ptime
  exact Computes.efficient <| ((Computes.of_ptime first).pair key).post fun _ h =>
    (h.fst.pair h.snd.snd).finiteCases (f := fun _ (p : F2 × F2) => some (p.1 - p.2)) fun _ => .const _

/-- The scheme runs in polynomial time if its level can be found in polynomial time. -/
theorem efficient_scheme {ℓ : ℕ → ℕ} (hℓ : O.Computes enc ℓ) :
    O.Samplable (fun n => (scheme (interface O (ℓ n))).gen) ∧
      O.PPT (fun n => Function.uncurry (scheme (interface O (ℓ n))).enc) ∧
      O.Efficient fun n => Function.uncurry (scheme (interface O (ℓ n))).dec := by
  have coins : PolyTimeWith O fun n => 32 * ℓ n := OTime.polyTimeWith (hℓ.post fun _ h => by ptime)
  exact ⟨⟨_, _, coins, efficient_gen, fun _ => rfl⟩,
    ⟨_, _, OTime.polyTimeWith (Computes.call (a := Sigma.fst) coins (.of_ptime PTree.self.fst)),
      efficient_enc, fun _ => rfl⟩,
    efficient_dec⟩

end PerfectCorrectness.Separation
