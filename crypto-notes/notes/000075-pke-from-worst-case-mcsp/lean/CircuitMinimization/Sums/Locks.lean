import CircuitMinimization.Sums.Locks.BothSummands

/-! # Locks

A lock carries one of two messages, according to a bit of the polynomial P at the point z + j. It is prepared without knowing z, it hides
j, and it is opened with few values of P. These are the two-outcome ciphertexts of note 000023 on shallow block ciphers. They are built in four steps.

1. A claim about a polynomial splits into two claims of half the degree (Splitting).
2. Encrypting under one of the two gives conditional ciphertexts for a point that the encryptor does not know (publicPoint).
3. Encrypting under both of them hides the index (hiddenIndex).
4. One conditional ciphertext for each value of the bit makes a lock (HiddenIndex.lock).

That paper treats the two recursions separately. Here they share one amplification lemma (envelope), which needs nothing but the secrecy of
the cipher. In particular a ciphertext need not look uniform, and this is what allows an arbitrary public seed. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace CircuitMinimization.Sums
open Pke Finset Locks
open Pke.Kdm (Str)

section
variable {C : Cipher} {h : ℕ} {K : BinField h} {σ : Type} [Fintype σ] {φ : K →+ F2} {P : (σ → K) → K}

/-- Put each message under a one-time pad, encrypt the pad under the claim that the bit selects this message, and permute the two
ciphertexts at random. One more bit of the witness points at the one whose claim is true. -/
theorem Locks.HiddenIndex.lock {A : Str} {d n q cost queries : ℕ} (S : HiddenIndex C φ P Unit (.of (A × C.Key)) d n q)
    (low : DegLT P d) (cheap : 5 * n + 5 * len A + 2 ≤ cost) (few : q ≤ queries) :
    Nonempty (Lock C (oracle φ P) (fun (z : Query K σ) (j : σ → K) => oracle φ P (z.1, z.2 + j)) A cost queries) := by
  let L : Combination K σ Unit := fun _ => (1, id)
  have value (y : σ → K) : combine P L y = fun j => P (j + y) := funext fun j => by simp [combine, L, add_comm y]
  choose witness write opens near using fun z : K × (σ → K) => S.secure L z (value z.2 ▸ degLT_translate low z.2)
  obtain ⟨short, few_bits, few_queries, circuit⟩ := S.small
  let F : Format C (Query K σ) A := ⟨.of (F2 → S.format.Ct × A), Option S.format.X, S.format.Q, fun p =>
    let chosen := p.1 (p.2.1.1 none)
    let m := S.format.dec (chosen.1, (fun a => p.2.1.1 (some a), p.2.1.2), p.2.2)
    (m.1.1 + chosen.2, fun o => o.elim m.1.2 m.2.1, m.2.2)⟩
  let I (z : Query K σ) : F.Simulator (oracle φ P) := {
    Ξ := .of (F2 × (F2 → A) × (F2 → S.Ω))
    witness := fun ξ => (fun o => o.elim ξ.1 (witness z (ξ.2.2 ξ.1)).1, (witness z (ξ.2.2 ξ.1)).2)
    write := fun ξ Λ a c => if c = ξ.1 then (write z (ξ.2.2 c) ((ξ.2.1 c, Λ.1 none), fun a => Λ.1 (some a), Λ.2), ξ.2.1 c + a)
      else (S.dummy (ξ.2.2 c), ξ.2.1 c)
    shift := fun ξ Λ => .pi fun c => .ite _ ((IsShift.const _).prodMk (.const_add _ .id)) (.const _)
    opens := fun ξ Y a => by
      have := opens z (ξ.2.2 ξ.1) (ξ.2.1 ξ.1, when ξ.1 (Y.1 none)) (fun a => Y.1 (some a), Y.2)
      simp only [Format.select] at this
      simp only [F, Format.select, Option.elim_none, Option.elim_some, ite_true, this, LinearBits.add_add_cancel_left]
      exact Prod.ext rfl (Prod.ext (funext fun o => by cases o <;> rfl) rfl) }
  refine ⟨F, ⟨?_, ?_, few_queries.trans few, ?_⟩, I, fun j a Y => ?_⟩
  · simp only [F, len_fun, len_prod, ZMod.card]
    omega
  · simp only [F, Fintype.card_option]
    omega
  · let In := (F2 → S.format.Ct × A) × ((Option S.format.X → F2) × (S.format.Q → Query K σ)) × (S.format.Q → F2)
    let All := (In × S.format.Ct × A) × (A × C.Key) × S.format.Selection
    have chosen := HasCirc.lookup (IsProj.id.fst.hasCirc (s := 0)) (IsProj.hasCirc (s := 0) (f := fun p : In => p.2.1.1 none) (by fun_prop))
    have inner := circuit.comp_proj (f := fun p : In × S.format.Ct × A => (p.2.1, (fun a => p.1.2.1.1 (some a), p.1.2.1.2), p.1.2.2))
      (by unfold In; fun_prop)
    have unmask := HasCirc.add (IsProj.hasCirc (s := 0) (f := fun p : All => p.2.1.1) (by fun_prop))
      (IsProj.hasCirc (s := 0) (f := fun p : All => p.1.2.2) (by fun_prop))
    have labels := IsProj.hasCirc (s := 0) (f := fun p : All => (fun o : Option S.format.X => o.elim p.2.1.2 p.2.2.1, p.2.2.2))
      (by fun_prop)
    exact (chosen.share (inner.share (unmask.prodMk labels))).mono (by simp only [len_prod, len_F2, ZMod.card]; omega)
  · refine ⟨.of (F2 × (F2 → A) × (F2 → S.Ω)), fun ω z c =>
      (S.enc L j (c + ω.1) (ω.2.1 c, when c (Y.1 none)) (fun a => Y.1 (some a), Y.2) (ω.2.2 c) z, ω.2.1 c + a (c + ω.1)),
      fun ω => .pi fun c => (S.affine _ _ _ _ _ _).prodMk (.const _), fun z => ?_⟩
    obtain ⟨β, bit⟩ : ∃ β, oracle φ P (z.1, z.2 + j) = β := ⟨_, rfl⟩
    have claim : oracle φ (combine P L z.2) (z.1, j) = β := by rw [← bit, value, oracle, oracle, add_comm z.2]
    have true_iff (c π β : F2) : c + (π + β) = β ↔ c = π := by decide +revert
    refine Cipher.Near.mono (n := Fintype.card F2 * n) ?_ (by rw [ZMod.card]; omega)
    -- The position π of the true claim is uniform, and so is the other message under its pad.
    rw [← law_comp_fst (e := fun _ (π : F2) => π + β) fun _ => law_add_right β]
    refine Indist.law_prod fun π => ?_
    rw [← law_comp_fst (e := fun _ (μ : F2 → A) => μ + fun c => if c = π then 0 else a (c + (π + β))) fun _ => law_add_right _]
    refine Indist.law_prod fun μ => ?_
    have both := Cipher.Near.pi (Ω := fun _ => S.Ω) (Ω' := fun _ => S.Ω) fun c : F2 => near z j (c + (π + β))
      (μ c + if c = π then 0 else a (c + (π + β)), when c (Y.1 none)) (fun a => Y.1 (some a), Y.2)
    have := Indist.map_shift both (f := fun (T : F2 → S.format.Ct) c =>
      (T c, (μ c + if c = π then 0 else a (c + (π + β))) + a (c + (π + β)))) (.pi fun c => (IsShift.apply c).prodMk (.const _))
    rw [law_map, law_map] at this
    refine (this.trans (.of_eq (law_congr fun ω => funext fun c => ?_))).mono le_rfl (add_zero _).le
    simp only [claim, true_iff, bit, Format.Simulator.run, I, Format.select]
    by_cases same : c = π
    · simp only [same, ite_true, add_zero, LinearBits.add_add_cancel_left]
      rfl
    · simp [same, LinearBits.add_add_cancel_right]

end

/-- **Locks exist for every polynomial of degree below the size 2^h of the field.** The number of questions is (λ 2^h)^O(h). It depends
neither on the number of variables nor on the cost of the cipher. -/
theorem lock : ∃ c, ∀ (C : Cipher) {h : ℕ} (K : BinField h) {σ : Type} [Fintype σ] (φ : K →+ F2) {P : (σ → K) → K} (A : Str)
    {y : ℕ}, 1 ≤ h → DegLT P (2 ^ h - 1) → Fintype.card σ ≤ y → len A ≤ y → (C.t * 2 ^ h) ^ h ≤ y →
    Nonempty (Lock C (oracle φ P) (fun (z : Query K σ) (j : σ → K) => oracle φ P (z.1, z.2 + j)) A (y ^ c)
      ((C.lam * 2 ^ h) ^ (c * h))) := by
  refine ⟨22, fun C h K σ _ φ P A y h_pos low dimension short large => ?_⟩
  replace low := low.mono (Nat.sub_le ..)
  have lam_pos : 0 < C.lam := lt_of_lt_of_le (by norm_num) C.long_keys
  have t_pos := lam_pos.trans_le C.lam_le
  have small {x : ℕ} (le : x ≤ C.t * 2 ^ h) : x ^ h ≤ y := (Nat.pow_le_pow_left le h).trans large
  have t_small := small (Nat.le_mul_of_pos_right C.t (Nat.two_pow_pos h))
  have field_small := small (Nat.le_mul_of_pos_left (2 ^ h) t_pos)
  have questions_small := small (Nat.mul_le_mul_right (2 ^ h) C.lam_le)
  have lam : C.lam ≤ y := C.lam_le.trans ((Nat.le_self_pow (by omega) _).trans t_small)
  have h_le : h ≤ y := Nat.lt_two_pow_self.le.trans ((Nat.le_self_pow (by omega) _).trans field_small)
  have base := C.long_keys.trans lam
  have lowest (J : Type) [Fintype J] (B : Str) (few : Fintype.card J ≤ (2 ^ h) ^ h) (short : len B ≤ y ^ 2) :=
    (publicPoint C σ φ (y := y ^ 9) (by monomial_bound base) h le_rfl _ (by
      have := few.trans field_small
      simp only [len_prod, len_fun, Fintype.card_prod, Fintype.card_fin, card_idx, K.len_eq, len_F2]
      rw [pow_right_comm]
      monomial_bound base)).elim (HiddenIndex.constant P J (A := B) low few)
  obtain ⟨S⟩ := hiddenIndex (by monomial_bound base) (le_trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans
    (Nat.le_mul_of_pos_left (y ^ 9) (by positivity))) (Nat.le_add_right ..)) lowest h le_rfl Unit (.of (A × C.Key)) (by simp)
    (by simp only [len_prod, len_fun, Fintype.card_fin, len_F2]; monomial_bound base)
  refine S.lock low ?_ ?_
  · rw [pow_right_comm _ 5, pow_right_comm _ 7, pow_right_comm _ 4]
    monomial_bound base
  · have lam' : C.lam ^ h ≤ (C.lam * 2 ^ h) ^ h := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos h)) h
    have field' : (2 ^ h) ^ h ≤ (C.lam * 2 ^ h) ^ h := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ lam_pos) h
    have one : 1 ≤ (C.lam * 2 ^ h) ^ h := Nat.one_le_pow _ _ (by positivity)
    rw [pow_right_comm _ 2, pow_right_comm _ 4, pow_mul']
    monomial_bound one

end CircuitMinimization.Sums
