import NoAdvice.Sanity.Games
import Shared.Cryptography.Efficient

/-! # The encryption game against eavesdroppers

The second stage of an attacker has nothing but its state and the ciphertext. This loses nothing, since the state has
room for the public key and for fresh coins. -/

noncomputable section
namespace NoAdvice.Paper
open Filter Complexity Cryptography

variable {p s c r T : ℕ → ℕ} {E : ∀ t, Encryption (Str (p t)) (Str (s t)) (Str t) (Str (c t))}

/-- **The public key is public.** An eavesdropper with `r t` coins sees the key and the ciphertext. It plays the game by
keeping the key and its coins in the state. -/
theorem ResistsChosenCiphertexts.eavesdropper (resists : ResistsChosenCiphertexts E T)
    (efficient : Encryption.IsEfficient E) (coins : PolyTime fun a : Σ t, Str (T t) => r a.1)
    (room : ∀ᶠ t in atTop, p t + r t ≤ T t) {D : ∀ t, Str (p t) × Str (c t) → Law F2} (time : RunsIn r D) :
    ∀ᶠ t in atTop, advantage (D t) ((E t).view fun _ => 0) ((E t).view fun _ => 1) ≤ 1 / T t := by
  obtain ⟨run, fast, eq⟩ := time
  obtain ⟨hp, -, hc⟩ := lengths_of_efficient efficient
  have close := resists
    (fun t => ⟨fun _ => 0, fun _ _ => 0, fun x _ => (fun b _ => b, fun i => if i < p t then orZero x.2 i else x.1 i)⟩)
    (fun t => ⟨fun _ => 0, fun x _ => x.2, fun x _ =>
      run t (fun i => orZero x.1 (p t + i), fun i => orZero x.1 i, x.2)⟩)
    ⟨by efficient, by dsimp only [Efficient, Function.uncurry]; polytime, by
      have state : PolyTime fun a : Σ t, (Str (T t) × Str (p t)) × List (Option (Str t)) => a.2.1.1 := by polytime
      have length := PTime.of_listed_fin state.ptime.listed
      dsimp only [Efficient, Function.uncurry]
      polytime⟩
    ⟨by efficient, by efficient, by
      have length : PTime enc fun a : Σ t, (Str (T t) × Str (c t)) × List (Option (Str t)) => r a.1 :=
        coins.ptime.pull (fun a : Σ t, (Str (T t) × Str (c t)) × List (Option (Str t)) => ⟨a.1, a.2.1.1⟩)
          (PTree.self.fst.node PTree.self.snd.fst.fst)
      have call : PolyTime fun a : Σ t, Str (r t) × Str (p t) × Str (c t) => run a.1 a.2 := fast
      dsimp only [Efficient, Function.uncurry]
      polytime⟩
  filter_upwards [close, room] with t close room
  have shown (b : F2) : ((unif (Str (T t))).ex fun coins => ((E t).ccaGame
      (fun _ key => (fun b _ => b, fun i : Fin (T t) => if i < p t then orZero key i else coins i))
      (fun _ x => run t (fun i => orZero x.1 (p t + i), fun i => orZero x.1 i, x.2)) b).pr (· = 1)) =
      (((E t).view fun _ _ => b).bind (D t)).pr (· = 1) := by
    have key (coins : Str (T t)) (key : Str (p t)) : (fun i : Fin (p t) =>
        orZero (fun i : Fin (T t) => if i < p t then orZero key i else coins i) i) = key := funext fun i => by
      simp [orZero, show i < T t by omega]
    have rest (coins : Str (T t)) (key : Str (p t)) : (fun i : Fin (r t) =>
        orZero (fun i : Fin (T t) => if i < p t then orZero key i else coins i) (p t + i)) =
        fun i : Fin (r t) => coins ⟨p t + i, by omega⟩ := funext fun i => by
      simp [orZero, show p t + i < T t by omega]
    have fair : (law fun (coins : Str (T t)) (i : Fin (r t)) => coins ⟨p t + i, by omega⟩) = unif _ :=
      law_coordinates fun i j h => Fin.ext (by simpa using h)
    simp only [Encryption.ccaGame, Encryption.view, key, rest, Law.pr, Law.ex_bind, Law.ex_map, eq, Function.comp]
    refine (Law.ex_comm ..).trans (Law.ex_congr _ fun k => (Law.ex_comm ..).trans (Law.ex_congr _ fun y => ?_))
    exact pr_unif_comp fair fun ρ => run t (ρ, k.1, y) = 1
  exact (congrArg₂ (|· - ·|) (shown 0) (shown 1)).ge.trans close

/-- **So conclusion (a) gives security in the textbook sense:** the encryptions of 0…0 and 1…1, together with the public
key, are indistinguishable for probabilistic polynomial time. -/
theorem indistinguishable_of_resists (efficient : Encryption.IsEfficient E)
    (resists : ∀ j, ResistsChosenCiphertexts E (· ^ j)) :
    UniformlyIndistinguishable (fun t => (E t).view fun _ => 0) fun t => (E t).view fun _ => 1 := fun D time => by
  obtain ⟨hp, -, hc⟩ := lengths_of_efficient efficient
  replace hp := hp.ptime
  replace hc := hc.ptime
  obtain ⟨r, run, hr, fast, eq⟩ := PSample.common (e := enc) (X := fun t => Str (p t) × Str (c t)) (Z := fun _ _ => F2)
    (f := D) (ppt_iff.1 time) (by ptime)
  obtain ⟨i, hi⟩ := (hp.addNat hr).pbound
  refine negligible_def.2 fun j => ?_
  have room : ∀ᶠ t in atTop, p t + r t ≤ t ^ (3 * i + j) := (eventually_ge_atTop 2).mono fun t two => by
    refine (hi t).trans (le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..)))
    rw [size_enc_nat, pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.mul_le_mul two two]) i
  have close := (resists _).eavesdropper (r := r) efficient (by have := hr.polyTime; polytime) room (D := D)
    ⟨fun t x => run t x.2 x.1, efficient_iff.2 (fast.pull
      (fun a : Σ t, Str (r t) × Str (p t) × Str (c t) => ⟨⟨a.1, a.2.2⟩, a.2.1⟩)
      ((PTree.self.fst.node PTree.self.snd.snd).node PTree.self.snd.fst)), eq⟩
  filter_upwards [close, eventually_ge_atTop 1] with t close one
  rw [advantage, abs_abs]
  refine close.trans (one_div_le_one_div_of_le (by positivity) ?_)
  exact_mod_cast Nat.pow_le_pow_right one (Nat.le_add_left ..)

/-- **A shared key is not enough.** A correct scheme loses if its secret key can be found from its public key. -/
theorem known_keys_lose (efficient : Encryption.IsEfficient E) {find : ∀ t, Str (p t) → Str (s t)}
    (fast : Efficient find) (finds : ∀ t, ∀ key ∈ (E t).gen.support, find t key.1 = key.2)
    (room : ∀ᶠ t in atTop, p t ≤ T t ∧ 4 ≤ T t ∧ (E t).CorrectForMostKeys (1 / T t)) :
    ¬ResistsChosenCiphertexts E T := fun resists => by
  have decrypts : Efficient fun t (x : Str 0 × Str (p t) × Str (c t)) =>
      if (E t).dec (find t x.2.1) x.2.2 = some 1 then (1 : F2) else 0 := by efficient [efficient.dec.call₂, fast.call]
  have close := resists.eavesdropper (r := fun _ => 0) efficient (by polytime) (room.mono fun _ h => h.1)
    (D := fun t x => .pure (if (E t).dec (find t x.1) x.2 = some 1 then 1 else 0))
    ⟨_, decrypts, fun _ _ => (law_const _).symm⟩
  obtain ⟨t, close, ⟨-, four, correct⟩, pos⟩ := (close.and (room.and (eventually_gt_atTop 0))).exists
  have wrong (m : Str t) : (((E t).view fun _ => m).pr fun x => (E t).dec (find t x.1) x.2 ≠ some m) ≤ 1 / T t := by
    refine le_trans ((E t).gen.ex_mono_support fun key possible => ?_) correct
    split_ifs with bad
    · exact Law.pr_le_one ..
    · have never : (E t).error key m = 0 := not_not.1 (not_exists.1 bad m)
      rw [Encryption.error, ← finds t key possible] at never
      exact never.le
  have quarter : (1 : ℝ) / T t ≤ 1 / 4 := one_div_le_one_div_of_le four_pos (mod_cast four)
  have ne : (0 : Str t) ≠ 1 := fun h => zero_ne_one (congrFun h ⟨0, pos⟩)
  have zero := ((E t).view fun _ => 0).pr_mono (E := fun x => (E t).dec (find t x.1) x.2 = some 1)
    fun x one (h : _ = some 0) => ne (Option.some.inj (h.symm.trans one))
  have one := wrong 1
  rw [Law.pr_not] at one
  replace close := (neg_le_abs _).trans close
  simp only [Law.bind_pure_comp, Law.pr_map, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at close
  linarith [wrong 0]

end NoAdvice.Paper
