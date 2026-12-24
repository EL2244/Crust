import ThreeXors.Paper.General.Translation.Basic
import ThreeXors.Paper.General.Translation.Machines
import ThreeXors.Paper.Translation.Conclusions

/-! # The schemes of the general construction, in the terms of the statements

The proof gives maps from one string to another. Here their arguments are joined, and their correctness and security
are stated with laws. All this is done for any family of schemes, whose member number `i p` serves the parameters p. -/

noncomputable section
namespace ThreeXors.Paper
open Complexity Cryptography Bridges

/-! ## One encryption scheme -/

/-- A string, cut or filled up to the length b. It is only used between lengths that are equal. -/
def resize {a b : ℕ} (x : Str a) : Str b := ofList b (toList x)

/-- The three maps of a scheme all of whose strings have B bits. -/
def encryptionMaps (E : Scheme) (B : ℕ) : EncryptionMaps B where
  gen ρ := resize (E.key (resize ρ))
  enc q := resize (E.enc (append (append (resize q.1) fun _ => q.2.1) (resize q.2.2)))
  dec q := answer (E.dec (append (resize q.1) (resize q.2)))

theorem correctForMostKeys_of_rare {E : Scheme} {δ : ℚ}
    (rare : prob (bits E.coins) (fun ρ => ∃ μ r, E.dec (append ρ (E.ct μ ρ r)) ≠ append (fun _ => 1) μ) ≤ δ) :
    (toEncryption E).CorrectForMostKeys δ := by
  refine le_trans (Law.pr_mono (unif (Str E.coins)) fun ρ ⟨b, errs⟩ => ?_)
    (((describes_bits E.coins).prob_le_iff _ _).1 rare)
  by_contra! right
  refine errs (Law.pr_eq_zero_iff.2 fun c honest wrong => wrong ?_)
  obtain ⟨r, rfl⟩ := mem_support_law.1 honest
  exact (congrArg answer (right (fun _ => b) r)).trans rfl

/-- If all four lengths are B, then nothing is resized. -/
theorem encryptionMaps_inherits {E : Scheme} {B : ℕ} (lengths : ∀ b ∈ [E.coins, E.keyLen, E.encCoins, E.ctLen], b = B)
    (claim : ∀ {p s c}, Cryptography.Encryption (Str p) (Str s) F2 (Str c) → Prop) (h : claim (toEncryption E)) :
    claim (encryptionMaps E B).scheme := by
  cases E
  simp only [List.forall_mem_cons] at lengths
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := lengths
  have same {a : ℕ} : @resize a a = id := funext ofList_toList
  rwa [encryptionMaps, same]

/-! ## One obfuscator -/

theorem secure_of_hides {l t S : ℕ} {ε : ℚ} {O : CircuitObfuscation.Obfuscator l t} (h : Generic.Hides O S ε) :
    (onDescriptions O).Secure circuits S ε := by
  intro c c' same D size
  have close := abs_le'.2 <| h c.flatten c'.flatten (c.run_flatten.trans (same.trans c'.run_flatten.symm)) _
    ((hasCircuit_unit_iff D).2 size)
  rw [← Rat.cast_le (K := ℝ), Rat.cast_abs, Rat.cast_sub] at close
  refine le_of_eq_of_le (congrArg₂ (|· - ·|) ?_ ?_) close <;> exact ((describes_bits O.coins).prob_eq _).symm

/-- A correct obfuscator needs a different program for each of the 2^t constant functions. -/
theorem DescriptionObfuscator.CorrectWith.outputs_le {l t r p : ℕ} {O : DescriptionObfuscator l t r p} {ρ : Str r}
    (correct : O.CorrectWith ρ) : t ≤ p := by
  have last (b : F2) : ∀ n, 0 < n → Fin.foldl n (fun _ _ => b) 0 = b
    | _ + 1, _ => Fin.foldl_succ_last ..
  have onto : Function.Surjective fun program => O.eval (program, 0) := fun y => by
    refine ⟨_, (correct (fun i _ _ _ => Fin.append (0 : Str (l + t)) y i) 0).trans (funext fun o => ?_)⟩
    have above : l < (o.natAdd (l + t)).val := by grind
    rw [Description.run, Description.wire, dite_eq_right above.not_gt, Fin.append_right, last _ _ (by omega)]
  exact (Nat.pow_le_pow_iff_right one_lt_two).1 (by simpa using Fintype.card_le_of_surjective _ onto)

/-! ## Families -/

variable {α ι : Type} [Coded α] {Ok : ι → Prop} {args : ι → List ℕ} {a₀ : ℕ} {n m : ι → ℕ} {H : ι → ℕ → Prop}

/-- Programs of one bit cannot be correct, so the strings of 2^(a₀ n) bits have at least 2^n bits. -/
theorem pos_of_obfuscates (h : Generic.Obfuscates Ok args a₀ n m H) (i : ι) (valid : Ok i) (pos : 0 < m i) :
    0 < a₀ := by
  obtain ⟨O, -, -, rare⟩ := h
  replace rare := ((describes_bits _).prob_le_iff _ _).1
    (rare (i, 0, 2) ⟨valid, Nat.zero_le _, Nat.le_self_pow pos.ne' 2⟩)
  obtain ⟨w, correct⟩ : ∃ w, ((O (i, 0, 2)).fix w).Keeps := by
    by_contra! errs
    refine rare.not_gt (lt_of_lt_of_eq ?_ (Law.pr_eq_one _ fun w good => errs w good.1).symm)
    rw [cast_inv, div_lt_one (by positivity)]
    exact one_lt_pow₀ one_lt_two (by positivity)
  have long : 2 ≤ 2 ^ (a₀ * n i) := (correct.onDescriptions 0).outputs_le
  exact Nat.pos_of_ne_zero fun zero => by simp [zero] at long

variable (i : α → ι) (valid : ∀ p, Ok (i p)) (numbers : PTime enc fun p => args (i p)) (pos : 0 < a₀)
  {B : α → ℕ} (same : ∀ p, B p = 2 ^ (a₀ * n (i p)))
include valid numbers pos same

/-- Each map reads a string of B bits, which pays for its running time. Translating the answers of the decryption oracle
triples the size of an attacker, which costs two bits. -/
theorem encryption_of_encrypts (h : Generic.Encrypts Ok args a₀ n m H) : ∃ E : ∀ p, EncryptionMaps (B p),
    (Efficient (fun p => (E p).gen) ∧ Efficient (fun p => (E p).enc) ∧ Efficient (fun p => (E p).dec)) ∧
    (∀ p, (E p).scheme.CorrectForMostKeys (1 / 2 ^ 2 ^ m (i p))) ∧
    ∀ p β, β + 2 ≤ 2 ^ m (i p) → H (i p) (β + 2) → (E p).scheme.CCA (2 ^ β) (1 / 2 ^ β) := by
  obtain rfl := funext same
  obtain ⟨E, key, encrypt, decrypt, h⟩ := h
  choose lengths correct secure using fun p => h (i p) (valid p)
  let B (p : α) := 2 ^ (a₀ * n (i p))
  have length {X : α → Type} [∀ p, Coded (X p)] {x : ∀ q : Σ p, X p, Str (B q.1)} (hx : PTime (ext enc X) x)
      {b : α → ℕ} (eq : ∀ p, b p = B p) : PTime (ext enc X) (b ·.1) := (PTime.of_listed_fin hx.listed).congr (eq ·.1)
  have reach {X : α → Type} [∀ p, Coded (X p)] {x : ∀ q : Σ p, X p, Str (B q.1)} (hx : PTime (ext enc X) x) :=
    IsWithinReach.of_long_argument (n := n) valid numbers pos (.of_listed_fin hx.listed)
  have resized {X : α → Type} [∀ p, Coded (X p)] {a b : α → ℕ} (ha : ∀ p, a p = B p) (hb : ∀ p, b p = B p)
      {x : ∀ q : Σ p, X p, Str (a q.1)} (hx : PTime (ext enc X) x) :
      PTime (ext enc X) fun q => (resize (x q) : Str (b q.1)) :=
    ptime_ofList ((PTime.of_listed_fin hx.listed).congr fun q => (hb q.1).trans (ha q.1).symm) (ptime_toList hx)
  have coins (p) := lengths p (E (i p)).coins (by simp)
  have keyLen (p) := lengths p (E (i p)).keyLen (by simp)
  have encCoins (p) := lengths p (E (i p)).encCoins (by simp)
  have ctLen (p) := lengths p (E (i p)).ctLen (by simp)
  refine ⟨fun p => encryptionMaps (E (i p)) (B p),
    ⟨polyTime_iff_ptime.2 ?_, polyTime_iff_ptime.2 ?_, polyTime_iff_ptime.2 ?_⟩, fun p => ?_, fun p β small hard => ?_⟩
  · have x : PTime (ext enc fun p => Str (B p)) fun q => q.2 := .var
    exact resized keyLen same ((reach x).call key (length x keyLen) (resized same coins x))
  · have x : PTime (ext enc fun p => Str (B p) × F2 × Str (B p)) fun q => q.2 := .var
    have message : PTime (ext enc fun p => Str (B p) × F2 × Str (B p)) fun q (_ : Fin 1) => q.2.2.1 :=
      .lam (.const _) x.snd.fst.weaken
    exact resized ctLen same <| (reach x.fst).call encrypt (length x.fst ctLen) <|
      ptime_append (ptime_append (resized same keyLen x.fst) message) (resized same encCoins x.snd.snd)
  · have x : PTime (ext enc fun p => Str (B p) × Str (B p)) fun q => q.2 := .var
    exact PTime.subst (f := fun _ y => answer y) (.of_finite answer) <| (reach x.fst).call decrypt (.const _) <|
      ptime_append (resized same coins x.fst) (resized same ctLen x.snd)
  · exact encryptionMaps_inherits (lengths p) (·.CorrectForMostKeys _)
      (cast_inv _ ▸ correctForMostKeys_of_rare (correct p))
  · refine encryptionMaps_inherits (lengths p) (·.CCA (2 ^ β) (1 / 2 ^ β)) ?_
    exact_mod_cast (secure_of_cca (secure p _ small hard) β.two_pow_pos (by rw [pow_add]; omega)).2

/-- The same for the obfuscators, where the parameters also give the shape (l, t) of the circuits. -/
theorem obfuscation_of_obfuscates {l t : α → ℕ} (inputs : PTime enc l) (size : PTime enc t)
    (small : ∀ p, l p ≤ 2 ^ m (i p) ∧ t p ≤ 2 ^ m (i p)) (h : Generic.Obfuscates Ok args a₀ n m H) :
    ∃ O : ∀ p, Str (B p) → DescriptionObfuscator (l p) (t p) (B p) (B p),
      (Efficient (fun p => Function.uncurry fun w => (O p w).obf) ∧
        Efficient (fun p => Function.uncurry fun w => (O p w).eval)) ∧
      ∀ p, 1 - 1 / 2 ^ 2 ^ m (i p) ≤ (unif _).pr fun w => (∀ ρ, (O p w).CorrectWith ρ) ∧
        ∀ β, H (i p) β → (O p w).Secure circuits (2 ^ β) (2 ^ l p / 2 ^ β) := by
  obtain rfl := funext same
  obtain ⟨O, obf, eval, rare⟩ := h
  let B (p : α) := 2 ^ (a₀ * n (i p))
  have reach {X : α → Type} [∀ p, Coded (X p)] {x : ∀ q : Σ p, X p, Str (B q.1)} (hx : PTime (ext enc X) x) :=
    IsWithinReach.of_long_argument (i := fun p => (i p, l p, t p)) (n := (n ·.1))
      (Ok := fun (i, l, t) => Ok i ∧ l ≤ 2 ^ m i ∧ t ≤ 2 ^ m i) (args := fun (i, l, t) => args i ++ [l, t])
      (fun p => ⟨valid p, small p⟩) (numbers.append (inputs.cons (size.cons (.const [])))) pos
      (.of_listed_fin hx.listed)
  refine ⟨fun p w => onDescriptions ((O (i p, l p, t p)).fix w), ⟨polyTime_iff_ptime.2 ?_, polyTime_iff_ptime.2 ?_⟩,
    fun p => ?_⟩
  · have x : PTime (ext enc fun p => Str (B p) × Description (l p) (t p) (t p) × Str (B p)) fun q => q.2 := .var
    exact (reach x.fst).call obf (.of_listed_fin x.fst.listed)
      (ptime_append x.fst (ptime_append (Description.ptime_flatten x.snd.fst) x.snd.snd))
  · have x : PTime (ext enc fun p => Str (B p) × Str (B p) × Str (l p)) fun q => q.2 := .var
    exact (reach x.fst).call eval size.weaken (ptime_append x.fst (ptime_append x.snd.fst x.snd.snd))
  · have mostly := (Law.pr_not ..).symm.trans_le <|
      ((describes_bits (B p)).prob_le_iff _ _).1 (rare (i p, l p, t p) ⟨valid p, small p⟩)
    rw [cast_inv, sub_le_comm] at mostly
    refine mostly.trans (Law.pr_mono _ fun w ⟨keeps, hides⟩ => ⟨keeps.onDescriptions, fun β hard => ?_⟩)
    have secure := secure_of_hides (hides β hard)
    rwa [Rat.cast_mul, cast_inv, mul_one_div, Rat.cast_natCast, Nat.cast_pow, Nat.cast_ofNat] at secure

end ThreeXors.Paper
