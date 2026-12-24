import TweakableRounds.OneBlock
import TweakableRounds.Time.Network
import TweakableRounds.Time.Simulation

/-!
# The running time of the reduction to a block cipher

This is the hybrid argument of `SecretKeys`, with circuits in place of programs. The reduction for round `i` answers the
distinguisher with the circuit of `Time/Network`, and plays every S-box but number `i` as in `Time/Simulation`. If the block cipher is
secure under `r` keys at once, one reduction with `r` oracles is enough.
-/

noncomputable section
namespace TweakableRounds
open Complexity Cryptography Equiv Finset Function

variable {X Tw M K : Type} [Bits X] [Bits Tw] [Bits M] {n w r q t c ℓ e lookups : ℕ} {η : ℝ}

/-- Averaging over coins or keys does not raise an advantage. -/
private theorem abs_ex_sub_le {α : Type} (μ : Law α) {φ ψ : α → ℝ} (h : ∀ a ∈ μ.support, |φ a - ψ a| ≤ η) :
    |μ.ex φ - μ.ex ψ| ≤ η := μ.ex_sub φ ψ ▸ (μ.abs_ex_le _).trans (μ.ex_le_const_support h)

/-- **One replacement.** If the laws of the S-boxes differ only in round `i`, a circuit that notices this can play the other S-boxes
itself, one after another, and so tell the two laws in round `i` apart. -/
theorem replace_one {μ ν : Fin r → Law (Perm X)} {i : Fin r} (same : ∀ k, k ≠ i → ν k = μ k)
    (simulable : ∀ k, Simulable r lookups c (μ k))
    (secure : TimedIndist q (t + (r - 1) * c) η ((μ i).map bothWays) ((ν i).map bothWays))
    {D : (Fin r → Perm X) → Bool} (hD : Calls (fun k => if k = i then q else lookups) t D) :
    |(Law.pi μ).pr (D · = true) - (Law.pi ν).pr (D · = true)| ≤ η := by
  suffices ∀ others : Finset (Fin r), i ∉ others → TimedIndist q (t + #others * c) η ((μ i).map bothWays) ((ν i).map bothWays) →
      Calls (fun k => if k = i then q else if k ∈ others then lookups else 0) t D →
      |(Law.pi μ).pr (D · = true) - (Law.pi ν).pr (D · = true)| ≤ η from
    this (univ.erase i) (by simp) (by simpa using secure) (hD.mono (fun k => by by_cases own : k = i <;> simp [own]) le_rfl)
  clear secure hD
  intro others apart secure hD
  induction others using Finset.induction_on generalizing t D with
  | empty =>
    obtain ⟨B, hB, rfl⟩ := hD.exists_within i fun k other => by simp [other]
    simp only [fun ξ : Fin r → Law (Perm X) => Law.pr_pi_apply ξ i fun π => B (bothWays π) = true]
    exact secure B (by simpa using hB)
  | insert k others new ih =>
    have other : k ≠ i := fun own => apart (own ▸ mem_insert_self k others)
    obtain ⟨B, small, plays⟩ := simulable k k hD (by simp [other])
    have average (ξ : Fin r → Law (Perm X)) (agrees : ξ k = μ k) :
        (Law.pi ξ).pr (D · = true) = B.ex fun D' => (Law.pi ξ).pr (D' · = true) :=
      (Law.ex_pi_update ξ k _).trans (((Law.pi ξ).ex_congr (agrees ▸ plays)).trans (Law.ex_comm ..))
    rw [average μ rfl, average ν (same k other)]
    rw [card_insert_of_notMem new, add_one_mul, add_comm _ c, ← add_assoc] at secure
    exact abs_ex_sub_le B fun D' mem => ih (mt mem_insert_of_mem apart) secure
      ((small D' mem).mono (fun j => by by_cases played : j = k <;> simp [played]) le_rfl)

/-- **The hybrid argument, with running times.** -/
theorem timed_hybrid [Faithful X] [Finite X] [Nonempty X] {keys : Law K} {C : K → (Fin r → Perm X) → Tweakable Tw M}
    {E : Law (Perm X)} (answer : ∀ key ∈ keys.support, Answerable w ℓ (C key)) (cheap : ∀ π ∈ E.support, HasCirc (bothWays π) e)
    (secure : TimedIndist (w * q) (t + overhead (len X) w r q ℓ e) η (E.map bothWays) (idealPermutation X)) :
    TimedIndist q t (r * η) (withBlockCipher keys C E) (withBlockCipher keys C (unif _)) := by
  refine fun D hD => abs_ex_sub_le keys fun key mem => ?_
  -- The hybrid whose first `i` S-boxes are uniform, and the probability that `D` accepts it.
  let mixed (i : ℕ) (k : Fin r) : Law (Perm X) := if k.val < i then unif _ else E
  let accepts (i : ℕ) : ℝ := (Law.pi (mixed i)).pr fun S => D (access (C key S)) = true
  have simulable (i k) : Simulable r (2 * w * q) (2 * w * q * e + 28 * len X * (2 * w * q) ^ 2) (mixed i k) := by
    unfold mixed
    split_ifs
    exacts [simulable_unif.mono (Nat.le_add_left ..), (simulable_of_hasCirc cheap).mono (Nat.le_add_right ..)]
  have step (i : Fin r) : |accepts i - accepts (i + 1)| ≤ η := by
    refine replace_one (i := i) (q := w * q) (fun k other => ?_) (simulable i) (fun B hB => ?_)
      ((hD.calls (answer key mem i)).mono (fun k => by split_ifs <;> rfl) le_rfl)
    · have := Fin.val_ne_of_ne other
      exact if_congr (by omega) rfl rfl
    · simp only [mixed, lt_irrefl, Nat.lt_add_one, ite_true, ite_false]
      refine secure B (hB.mono le_rfl ?_)
      -- The time allowed for playing S-box `i` is not needed, and pays for the selections.
      obtain ⟨others, rfl⟩ := Nat.exists_eq_add_one.2 i.pos
      have := Nat.mul_le_mul_left (len X) (Nat.le_mul_self (w * q))
      simp only [overhead, Nat.add_sub_cancel]
      grind
  calc
    _ = dist (accepts 0) (accepts r) := by
      simp only [accepts, show mixed r = fun _ => unif _ from funext fun k => ite_eq_left k.2]
      rfl
    _ ≤ ∑ _i ∈ range r, η := dist_le_range_sum_of_dist_le r fun lt => step ⟨_, lt⟩
    _ = r * η := by simp

/-- With all the S-boxes as oracles, there is nothing to play, and they are replaced at once. -/
theorem timed_many_keys [Finite X] {keys : Law K} {C : K → (Fin r → Perm X) → Tweakable Tw M} {E : Law (Perm X)} (hr : 1 ≤ r)
    (answer : ∀ key ∈ keys.support, Answerable w ℓ (C key))
    (secure : TimedIndist (2 * r * w * q) (t + 2 * q * ((r + 1) * ℓ + 3 * w * len X)) η ((E.iid (Fin r)).map access)
      (idealCipher (Fin r) X)) :
    TimedIndist q t η (withBlockCipher keys C E) (withBlockCipher keys C (unif _)) := by
  refine fun D hD => abs_ex_sub_le keys fun key mem => ?_
  obtain ⟨B, hB, same⟩ := ((hD.calls (answer key mem ⟨0, hr⟩)).mono (m' := fun _ => 2 * w * q)
    (fun k => by split_ifs <;> nlinarith) le_rfl).exists_within_access
  have close := secure B (hB.mono (by simp; grind) (by grind))
  rw [idealCipher, law, unif_fun] at close
  show |(E.iid (Fin r)).pr (fun S => D (access (C key S)) = true) -
    ((unif (Perm X)).iid (Fin r)).pr fun S => D (access (C key S)) = true| ≤ η
  simp only [congrFun same]
  exact close

/-- **Theorem 1.1 with a secure block cipher under `r` secret keys.** -/
theorem secret_sboxes_timed : Statements.SecretSBoxesTimed := by
  intro Tw _ _ n w r q t ℓ e δ η layer E hw hr hδ universal cheap_layers cheap_cipher sprp ε small
  have secure := main (Str n) Tw w r q 0 δ layer hw hr hδ universal
  simp only [Nat.cast_zero, zero_add] at secure
  exact (timed_hybrid (fun T mem => answerable_network fun i => cheap_layers i _ (Law.mem_support_pi.1 mem i)) cheap_cipher
    (by simpa using sprp)).trans (.of_queryIndist (secure small).queryIndist)

/-- **The same, from security under `r` keys at once.** -/
theorem secret_sboxes_many_keys : Statements.SecretSBoxesManyKeys := by
  intro Tw _ _ n w r q t ℓ δ η layer E hw hr hδ universal cheap_layers sprp ε small
  have secure := main (Str n) Tw w r q 0 δ layer hw hr hδ universal
  simp only [Nat.cast_zero, zero_add] at secure
  exact (timed_many_keys hr (fun T mem => answerable_network fun i => cheap_layers i _ (Law.mem_support_pi.1 mem i))
    (by simpa using sprp)).trans (.of_queryIndist (secure small).queryIndist)

/-- The cascade is answered as a network of width one. -/
theorem answerable_cascade {h : Fin r → Tw → Str n} (cheap : ∀ i, HasCirc (h i) ℓ) : Answerable 1 (2 * (ℓ + n)) (cascade h) := by
  have hash : ∀ i, HasCirc (roundHash h i) ℓ
    | 0 => (IsProj.const 0).hasCirc
    | i + 1 => by rw [roundHash]; split_ifs; exacts [cheap _, (IsProj.const 0).hasCirc]
  have block : IsProj fun x : Fin 1 → Str n => x 0 := .apply 0
  have state : IsProj fun (x : Str n) (_ : Fin 1) => x := .pi fun _ => .id
  have layer (i) : HasCirc (access (cascadeLayers h i)) (2 * (ℓ + n)) := by
    refine ((state.comp_circ (((block.comp IsProj.id.snd.snd).hasCirc (s := 0)).add
      (((hash i).add (hash (i + 1))).comp_proj IsProj.id.fst))).mono (by simp; omega)).congr ?_
    rintro ⟨t, forward, x⟩
    funext a
    obtain rfl := Subsingleton.elim a 0
    cases forward
    exacts [congrArg (· (x 0)) (addRight_symm_str _), rfl]
  refine fun i => (((answerable_network layer i).comp_proj fun z : Tw × Bool × Str n => (z.1, z.2.1, fun _ => z.2.2)).then_gates
    (block.hasCirc (s := 0))).congr ?_
  rintro S ⟨t, _ | _, x⟩ <;> simp only [access, network_cascadeLayers] <;> rfl

/-- **Corollary 11.2, with running times.** -/
theorem lrw2_timed : Statements.LRW2Timed := by
  intro Tw _ _ n r q t ℓ e δ η H E hr xor hδ small cheap_hashes cheap_cipher sprp
  have secure := even_mansour Tw n r q 0 δ (shifted H) hr (le_trans (by positivity) hδ) xor.shifted
    (almostUniform_shifted H hδ) (by simpa using small)
  exact (timed_hybrid (fun h mem => answerable_cascade fun i => cheap_hashes _ (Law.mem_support_pi.1 mem i)) cheap_cipher
    (by simpa using sprp)).trans (.of_queryIndist (by simpa [withBlockCipher_shifted] using secure.queryIndist))

/-- **The same, from security under `r` keys at once.** -/
theorem lrw2_many_keys : Statements.LRW2ManyKeys := by
  intro Tw _ _ n r q t ℓ δ η H E hr xor hδ small cheap_hashes sprp
  have secure := even_mansour Tw n r q 0 δ (shifted H) hr (le_trans (by positivity) hδ) xor.shifted
    (almostUniform_shifted H hδ) (by simpa using small)
  exact (timed_many_keys hr (fun h mem => answerable_cascade fun i => cheap_hashes _ (Law.mem_support_pi.1 mem i))
    (by simpa using sprp)).trans (.of_queryIndist (by simpa [withBlockCipher_shifted] using secure.queryIndist))

end TweakableRounds
