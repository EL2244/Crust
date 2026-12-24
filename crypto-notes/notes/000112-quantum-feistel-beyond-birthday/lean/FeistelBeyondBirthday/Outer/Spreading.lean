import FeistelBeyondBirthday.Outer.FreshEntry
import FeistelBeyondBirthday.Outer.Peeling

/-! # Good keys spread every tuple evenly

Step 3 of Lemma 12.2. A plaintext that reads two fresh entries in a row reaches a given ciphertext with probability `1 / B²`.
Under a good key every plaintext of a tuple does so, if they are taken in the order of their phases. The order depends on the key,
but there are few phases, so we can afford to guess it. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Finset Function

namespace Outer
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {r t : ℕ}

/-- One more plaintext. The event `E` depends only on the paths of the plaintexts in `S`, and `x` avoids them in two rounds. -/
theorem pr_alone_twice_le {E : (Fin r → G → G) → Prop} (S : Set (G × G))
    (paths : ∀ key key', (∀ x' ∈ S, ∀ i, firstRounds feistelRound key' i x' = firstRounds feistelRound key i x') →
      E key → E key') {h : ℕ} (hr : h + 1 < r) (x y : G × G) :
    ((unif (Fin r → G → G)).pr fun key => E key ∧ (∀ x' ∈ S, entry key h x' ≠ entry key h x) ∧
      (∀ x' ∈ S, entry key (h + 1) x' ≠ entry key (h + 1) x) ∧ network feistelRound key x = y) ≤
      (unif (Fin r → G → G)).pr E / Fintype.card G ^ 2 := by
  -- The state that `x` must reach after the two rounds. It does not depend on their tables.
  obtain ⟨goal, reach, fixed⟩ : ∃ goal : (Fin r → G → G) → G × G,
      (∀ key, network feistelRound key x = y → goal key = (entry key (h + 1) x, entry key (h + 1 + 1) x)) ∧
      ∀ i ≤ h + 1, ∀ key w, goal (overwrite i x key w) = goal key :=
    ⟨fun key => (firstRounds feistelRound key (h + 1 + 1) * (network feistelRound key)⁻¹) y,
      fun key e => by simp [← e, state_succ hr], fun i hi key w => by simp only [decrypt_overwrite (Nat.lt_succ_of_le hi) hr]⟩
  rw [sq, ← div_div]
  calc _ ≤ ((unif (Fin r → G → G)).pr fun key =>
        E key ∧ (∀ x' ∈ S, entry key h x' ≠ entry key h x) ∧ entry key (h + 1) x = (goal key).1) / Fintype.card G := by
        refine pr_le_of_fresh hr x (fun key w ⟨hE, alone, alone', e⟩ => ⟨?_, ?_, ?_⟩) fun key w hF hF' => ?_
        · exact paths _ _ (fun x' hx' => firstRounds_overwrite_of_ne (alone' x' hx')) hE
        · simpa only [entry_overwrite_of_le (Nat.le_add_right h 1)] using alone
        · rw [entry_overwrite_of_le le_rfl, fixed _ le_rfl, reach key e]
        · have := fixed _ le_rfl key w
          rw [reach _ hF.2.2.2, reach _ hF'.2.2.2] at this
          exact (Prod.mk.inj this).2
    _ ≤ _ := by
        gcongr
        refine pr_le_of_fresh (Nat.lt_of_succ_lt hr) x (fun key w ⟨hE, alone, _⟩ => ?_) fun key w hF hF' => ?_
        · exact paths _ _ (fun x' hx' => firstRounds_overwrite_of_ne (alone x' hx')) hE
        · rw [hF.2.2, hF'.2.2, fixed _ (Nat.le_add_right h 1)]

/-- Plaintext `a` of the tuple `X` reaches `Y a`. In round `start a` and the next, it reads entries that no other plaintext of its own
or a lower phase reads. -/
def ArrivesAlone (X Y : Fin t → G × G) (phase start : Fin t → ℕ) (key : Fin r → G → G) (S : Finset (Fin t)) : Prop :=
  ∀ a ∈ S, network feistelRound key (X a) = Y a ∧ ∀ a' ∈ S, a' ≠ a → phase a' ≤ phase a →
    entry key (start a) (X a') ≠ entry key (start a) (X a) ∧ entry key (start a + 1) (X a') ≠ entry key (start a + 1) (X a)

theorem pr_arrivesAlone_le (X Y : Fin t → G × G) (phase start : Fin t → ℕ) (hr : ∀ a, start a + 1 < r) (S : Finset (Fin t)) :
    ((unif (Fin r → G → G)).pr fun key => ArrivesAlone X Y phase start key S) ≤ (1 / Fintype.card G ^ 2) ^ #S := by
  induction S using Finset.induction_on_max_value phase with
  | empty => simpa using Law.pr_le_one _ _
  | insert a S ha last ih =>
    have paths (key key' : Fin r → G → G)
        (same : ∀ x' ∈ X '' S, ∀ i, firstRounds feistelRound key' i x' = firstRounds feistelRound key i x')
        (hS : ArrivesAlone X Y phase start key S) : ArrivesAlone X Y phase start key' S := fun b hb =>
      ⟨(same _ ⟨b, hb, rfl⟩ r).trans (hS b hb).1, fun b' hb' => by
        simpa only [entry, same _ ⟨b, hb, rfl⟩, same _ ⟨b', hb', rfl⟩] using (hS b hb).2 b' hb'⟩
    rw [card_insert_of_notMem ha, pow_succ, mul_one_div]
    refine le_trans (Law.pr_mono _ fun key hkey => ?_) ((pr_alone_twice_le _ paths (hr a) (X a) (Y a)).trans (by gcongr))
    obtain ⟨arrives, alone⟩ := hkey a (mem_insert_self a S)
    have alone (b) (hb : b ∈ S) := alone b (mem_insert_of_mem hb) (fun e => ha (e ▸ hb)) (last b hb)
    refine ⟨fun b hb => (hkey b (mem_insert_of_mem hb)).imp_right fun h b' hb' => h b' (mem_insert_of_mem hb'), ?_, ?_, arrives⟩
    · rintro _ ⟨b, hb, rfl⟩; exact (alone b hb).1
    · rintro _ ⟨b, hb, rfl⟩; exact (alone b hb).2

/-- **The transition probabilities under a good key.** Each plaintext loses only a factor `p r`, for guessing its phase and the
round in which it is alone. -/
theorem pr_peels_and_maps_le {D K : ℝ} {p : ℕ} (hK : 0 < K) (hD : t ≤ D) (hp : D < Real.exp (p / K)) {X : Fin t → G × G}
    (hX : X.Injective) (Y : Fin t → G × G) :
    ((unif (Fin r → G → G)).pr fun key => Peels key D K ∧ network feistelRound key ∘ X = Y) ≤
      (p * r / Fintype.card G ^ 2) ^ t := by
  have size : (#(univ.image X) : ℝ) ≤ D := by simpa [card_image_of_injective _ hX] using hD
  calc _ ≤ (unif (Fin r → G → G)).pr fun key => ∃ guess : Fin t → Fin p × Fin (r - 1),
        ArrivesAlone X Y (fun a => (guess a).1) (fun a => (guess a).2) key univ := by
        refine Law.pr_mono _ fun key ⟨good, maps⟩ => ?_
        obtain ⟨phase, hphase⟩ := good.exists_phases hK size (size.trans_lt hp)
        have mem (a) : X a ∈ univ.image X := mem_image_of_mem X (mem_univ a)
        choose start hr alone alone' using fun a => (mem_loners.1 (hphase _ (mem a)).2).2
        exact ⟨fun a => (⟨phase (X a), (hphase _ (mem a)).1⟩, ⟨start a, by have := hr a; omega⟩), fun a _ =>
          ⟨congrFun maps a, fun a' _ ne le =>
            ⟨alone a _ (mem_filter.2 ⟨mem a', le⟩) (hX.ne ne), alone' a _ (mem_filter.2 ⟨mem a', le⟩) (hX.ne ne)⟩⟩⟩
    _ ≤ Fintype.card (Fin t → Fin p × Fin (r - 1)) * (1 / Fintype.card G ^ 2) ^ #(univ : Finset (Fin t)) :=
        Law.pr_exists_le_card_mul_const _ fun guess =>
          pr_arrivesAlone_le X Y _ _ (fun a => by have := (guess a).2.2; omega) _
    _ ≤ _ := by
        simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, card_univ, Nat.cast_pow, Nat.cast_mul]
        rw [← mul_pow, mul_one_div]
        gcongr
        omega

end Outer

end FeistelBeyondBirthday
