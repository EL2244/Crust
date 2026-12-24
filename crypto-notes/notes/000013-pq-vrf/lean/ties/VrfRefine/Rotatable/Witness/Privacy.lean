import VrfRefine.Rotatable.Witness.Pins
/-! # The claim on privacy has content -/
noncomputable section
namespace VrfRefine.Rotatable.Witness
open Classical Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Common
open Vrf.Math (F320)
open Rust (bytes unbytes)
open Play
variable {cap N : ℕ} {long : Bool}

/-- For all outside calls, the keys and labels of the back are those that the crate returns. -/
theorem parts_pin [X : Ext] : (∀ j b k t v, keys.SecretKey.generate Rotatable.tape (size long) (parity j.bodd) (unbytes (.ofFn b)) = ok (.Ok k, t) →
      k.to_bytes = ok v → made long j b = some v.deref) ∧
    ∀ sk k, keys.SecretKey.from_bytes (size long) sk = ok (.Ok k) → (∀ u, k.public.to_bytes = ok u → publicOf long sk = some (bytes u.val)) ∧
      ∀ x y, keys.SecretKey.label asIs k x = ok y → labelOf long sk x = some y :=
  ⟨fun j b k t v e e' => by simp only [made, e, e', bind_tc_ok, uncurry_apply_pair, opt, Option.elim_some, got_ok], fun sk k e =>
    ⟨fun u a => by simp only [publicOf, opened, e, a, bind_tc_ok, opt, Option.elim_some, keys.SecretKey.public_key, got_ok],
      fun x y a => by simp only [labelOf, opened, e, a, bind_tc_ok, opt, Option.elim_some, map_ok, got_ok]⟩⟩
/-- The back replies with these values, and orders the proof that the statement names. -/
theorem back_pin [X : Ext] (s : Fin N → Option Octets) (j j' : Fin N) (l k k') (e : s j = some k) (e' : s j' = some k') :
    (∀ p, publicOf long k = some p → back (cap := cap) long (.pub j l) s = pure (p, s)) ∧
    (∀ x y, labelOf long k x = some y → back (cap := cap) long (.label j l x) s = pure (y, s)) ∧
    back (cap := cap) long (.key j) s = pure (some ((bytes k.val).take (keyBits long / 8)), s) ∧
    (∀ p, back (cap := cap) long (.prove (.direct p []) j j l) s = (·, s) <$> call (Sum.inr (long, .key k))) ∧
    (∀ p r (xs : Slice Octets), r ≠ [] → r.map (·.1) = xs.val →
      back (cap := cap) long (.prove (.direct p r) j j l) s = (·, s) <$> call (Sum.inr (long, .labels k xs))) ∧
    (∀ p p' r (y y' : Slice keys.Label), r.map (·.1) = y.val → r.map (·.2) = y'.val →
      back (cap := cap) long (.prove (.rotate p p' r) j j' l) s = (·, s) <$> call (Sum.inr (long, .rotation k k' y y'))) ∧
    ∀ i, s i = none → back (cap := cap) long (.pub i l) s =
      (fun b => (((made long i b).bind (publicOf long)).getD [], Function.update s i (made long i b))) <$> sample (unif _) := by
  have sl {α} (y : Slice α) : slice y.val = some y := (dif_pos y.property).trans (congrArg some (Slice.ext _ _ (by simp)))
  refine ⟨fun p a => ?_, fun x y a => ?_, ?_, fun p => ?_, fun p r xs n a => ?_, fun p p' r y y' a a' => ?_, fun i a => ?_⟩
  · simp only [back, e, Option.elim_some, map_pure, Option.bind_some, a, Option.getD_some]
    rw [← e, Function.update_eq_self]
  · simp only [back, e, Option.bind_some, a, Option.getD_some]
  · simp only [back, e, Option.map_some]
  · simp only [back, e, Option.bind_some, ordered, Option.elim_some]
  · rcases r with _ | ⟨x, r⟩
    · exact (n rfl).elim
    · simp only [back, e, Option.bind_some, ordered, a, sl, Option.map_some, Option.elim_some]
  · simp only [back, e, e', Option.bind_some, ordered, a, a', sl, Option.map_some, Option.elim_some]
  · simp only [back, a, Option.elim_none, Functor.map_map]
/-- On each table the back makes a key of the right parity, and shows its public key and its labels. -/
theorem back_met [X : Ext] {g : Table cap} (hc : 2 ^ 25 ≤ cap) (hX : Computes X g) (j b) : ∃ sk k, made long j b = some sk ∧
    val g (readSecret long (bytes sk.val)) = some k ∧ k.2.odd = j.bodd ∧ publicOf long sk = some (writePub k.2) ∧
    ∀ x, (labelOf long sk x).map lab = some (val g (eval k (bytes x.val))) := by
  have E := evaluates cap g X long hc hX
  have d := good_secret (g := g) (long := long) (bits Fin.val (number ((List.ofFn b).take (keyBits long / 8))))
    (n := 2 * word 127 (number ((List.ofFn b).drop (keyBits long / 8)) / 2) + j.bodd.toNat) (by
      have := (word 127 (number ((List.ofFn b).drop (keyBits long / 8)) / 2)).2; have := j.bodd.toNat_le; omega)
  refine ⟨_, _, made_eq E j b, d, ?_, publicOf_eq (verifies cap g X long hc hX) E d, fun x => by rw [labelOf_eq E d, Option.map_some, lab_unlab]⟩
  simp only [secret, pub, val_bind, val_map, val_pure]
  cases j.bodd <;> simp
/-- An attacker that challenges two names and tests the label. -/
def asks (x₀ x₁ : Octets) (f : Option keys.Label → Prop) : Spy cap 1 := f <$> call (Call.challenge x₀ x₁)
/-- Pin: the game runs the crate, and the label is that of the name that the bit picks. -/
theorem directory_pin (X : Ext) (D cut b x₀ x₁ f) (sk : _ → Octets) (y : _ → keys.Label) (e : ∀ s, made long 0 s = some (sk s))
    (e' : ∀ s, labelOf long (sk s) (if b then x₁ else x₀) = some (y s)) :
    directory long D cut X b (asks (cap := cap) x₀ x₁ f) = (fun s => f (some (y s))) <$> sample (unif _) := by
  simp only [directory, serving, run, asks, serve_seq, serve_call, serve_map, back, Option.elim_none, Functor.map_map, bind_map_left,
    _root_.map_bind, via_bind, via_sample]
  refine bind_congr fun a => ?_
  rw [Vrf.Transparency.front, if_neg (by simp), serve_map, serve_call, back, Function.update_self, show made long (0 : Fin 1) a = _ from e a,
    Option.bind_some]
  simp only [Option.bind_some, e']
  rfl
/-- Control: a test that holds the key tells the two names apart, unless they share a hash. The game bars the theft of that key. -/
theorem key_tells [X : Ext] {g : Table cap} (hc : 2 ^ 25 ≤ cap) (hX : Computes X g) (j b sk) (e : made long j b = some sk) (x₀ x₁ : Octets)
    (n : val g (input (bytes x₀.val)) ≠ val g (input (bytes x₁.val))) : labelOf long sk x₀ ≠ labelOf long sk x₁ := fun a => by
  obtain ⟨_, k, e', -, -, -, l⟩ := back_met (long := long) hc hX j b
  cases e.symm.trans e'
  have := Option.some.inj ((l x₀).symm.trans (a ▸ l x₁))
  simp only [eval, val_map] at this
  replace this : label _ _ _ = label _ _ _ := this
  have α := k.2.α.ne_zero
  revert this; cases k.2.odd <;> simp [label, n]
/-- With 12 generations, 2^40 proofs of at most 3 names, 2^64 calls and 2^22 counters, the error is below 2^-57. -/
theorem blur_size : blur false 3 2 (2 ^ 22) 12 (2 ^ 64) (2 ^ 40) ≤ 1 / 2 ^ 57 := by
  have l2 := Real.log_two_lt_d9
  have f : (1 - 7 / 2 ^ 16 : ℝ) ^ 2 ^ 22 ≤ 1 / (2 ^ 200) ^ 2 :=
    calc _ ≤ Real.exp (-(7 / 2 ^ 16)) ^ 2 ^ 22 := pow_le_pow_left₀ (by norm_num) (Real.one_sub_le_exp_neg _) _
      _ = Real.exp ((2 ^ 22 : ℕ) * -(7 / 2 ^ 16)) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (-((400 : ℕ) * Real.log 2)) := by gcongr; push_cast; nlinarith
      _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, ← pow_mul, one_div]
  have c : (((2 ^ 40).choose (2 + 1) : ℕ) : ℝ) ≤ (2 ^ 40) ^ 3 := by exact_mod_cast Nat.choose_le_pow (2 ^ 40) 3
  simp only [blur, most, keyBits, show 320 = 160 + 160 from rfl, pow_add]
  generalize (1 - 7 / 2 ^ 16 : ℝ) ^ 2 ^ 22 = x, (((2 ^ 40).choose (2 + 1) : ℕ) : ℝ) = y at *
  norm_num at *
  linarith
end VrfRefine.Rotatable.Witness
