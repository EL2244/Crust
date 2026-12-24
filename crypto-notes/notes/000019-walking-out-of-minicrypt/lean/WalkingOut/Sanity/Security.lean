import WalkingOut.OneMask
import Shared.Cryptography.PublicKey.Guessing

/-!
# Checks on the notion of security

The statements have deterministic eavesdroppers and keys of one bit, and neither is a restriction. The bound on Eve's
size is a real one: the transcript that she is given is enough for a large circuit to find the key.
-/

namespace WalkingOut.Sanity
open Complexity Cryptography
open scoped RightActions
variable {V : Type} [Bits V] {P : Law (Outcome V)} {S : ℕ} {ε : ℝ}

/-- A randomized circuit does no better than a deterministic one. -/
theorem coins_do_not_help_eve (secure : Secure P S ε) {r : ℕ} {E : Str r × V → Bool} (size : HasCirc E S) :
    (((unif (Str r)).prod P).pr fun (coins, o) => E (coins, o.view) = o.bob) ≤ 1 / 2 + ε :=
  (unif (Str r)).ex_le_const fun coins => secure (fun view => E (coins, view)) (size.comp_proj (by fun_prop))

/-- From `r` parallel sessions Bob gets a key of `r` bits that looks uniform, even beside all the transcripts. -/
theorem long_keys (secure : Secure P (S + 1) ε) (r : ℕ) :
    PseudorandomGiven ((P.iid (Fin r)).map fun o => (fun i => (o i).view, fun i => F2.ofBool (o i).bob)) S (r * ε) := by
  have one_bit : (P.map fun o => (o.view, F2.ofBool o.bob)) ≈[S, ε] (P.map (·.view)).prod (unif F2) :=
    Unpredictable.looks_uniform fun E size =>
      (P.pr_mono fun o right => by simp_all).trans (secure (fun view => F2.toBool (E view)) size.toBool)
  have all_bits := (one_bit.iid (Fin r)).map_proj (f := fun x => (fun i => (x i).1, fun i => (x i).2)) (by fun_prop)
  rw [Fintype.card_fin, Law.iid, Law.iid, Law.pi_prod, Law.pi_map, Law.pi_map, ← unif_pi] at all_bits
  exact all_bits

/-- Alice's key of `r` bits differs from his with probability at most `r` times the error of one session. -/
theorem long_keys_agree (r : ℕ) :
    ((P.iid (Fin r)).pr fun o => (fun i => (o i).alice) ≠ fun i => (o i).bob) ≤ r * error P := by
  simp only [Function.ne_iff]
  simpa [error] using (P.iid (Fin r)).pr_exists_le_card_mul_const fun i =>
    (Law.pr_pi_apply (fun _ => P) i fun o => o.alice ≠ o.bob).le

/-- Parties who remember nothing share no secret, since Eve computes Bob's key as he does. -/
theorem no_memory_no_secret {C M : Type} [Finite C] [Nonempty C] [Bits C] [Bits M] {P : Forgetful 0 C M}
    (size : P.Sized S) (secure : Secure P.run S ε) : 1 / 2 ≤ ε := by
  have bound := secure (fun sent => P.bobKey (sent, 0)) (size.2.2.2.comp_proj (IsProj.id.prodMk (.const _)))
  have always : ((P.after P.messages).pr fun x => P.bobKey (x.1, 0) = P.bobKey (x.1, x.2.2)) = 1 :=
    Law.pr_eq_one _ fun x => by rw [Subsingleton.elim x.2.2 0]
  linarith [always.symm.trans_le bound]

/-- Against large enough circuits, the walk has almost no security at all. -/
theorem large_circuits_break_the_walk (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F] (n k lam : ℕ)
    [Fact (k < n)] : ∃ S, ∀ ε, Secure (walk F n k lam) S ε →
      1 / 2 - error (walk F n k lam) - numRuns k lam * zeroColumnChance F n k ≤ ε := by
  classical
  have := Fintype.ofFinite (Code F n k)
  obtain ⟨_, attack⟩ := no_stronger_than_one_mask
  obtain ⟨E, size, success⟩ :=
    attack F n k lam _ (fun (x, y) => ∃ g : Mask F n, x <• g = y) (.table _) fun _ _ => decide_eq_true_iff
  obtain ⟨S, size⟩ : ∃ S, HasCirc E S := ⟨_, size⟩
  refine ⟨S, fun ε secure => ?_⟩
  have bound : ((walk F n k lam).pr fun o => E o.view = o.bob) ≤ 1 / 2 + ε := secure E size
  linarith

end WalkingOut.Sanity
