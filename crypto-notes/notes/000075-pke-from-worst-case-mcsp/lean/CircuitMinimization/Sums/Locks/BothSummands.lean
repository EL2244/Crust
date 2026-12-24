import CircuitMinimization.Sums.Locks.HiddenIndex

/-! # One level of the recursion that hides the index

Each copy holds two ciphertexts, one for each summand, which share their labels. The witness says which of the two can be opened, and
what the copy's bit of the key is. The labels of these two bits are the message. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace CircuitMinimization.Sums.Locks
open Pke Finset
open Pke.Kdm (Str)

variable {C : Cipher} {h : ℕ} {K : BinField h} {σ : Type} [Fintype σ] {φ : K →+ F2} {P : (σ → K) → K}

section Format
variable {G A : Str} (F : Format C G (.of (Bool → C.Key))) {Ω : Type} [Finite Ω] [Nonempty Ω] {e : ℕ}
  (E : Envelope C (F2 → F.Ct) A Ω e)

/-- The witness has, for each copy, the side (at true), the bit of the key (at false), and a witness for the ciphertext on that side. -/
abbrev pairs : Format C G A where
  Ct := E.Ct
  X := Copy C × (Bool ⊕ F.X)
  Q := Copy C × F.Q
  dec p :=
    let contents := E.dec (fun t => p.2.1.1 (t, .inl false), p.1)
    let opened (t : Copy C) := F.dec (contents.1 t (p.2.1.1 (t, .inl true)),
      (fun a => p.2.1.1 (t, .inr a), fun k => p.2.1.2 (t, k)), fun k => p.2.2 (t, k))
    (contents.2, fun a => Sum.elim (opened a.1).1 (opened a.1).2.1 a.2, fun k => (opened k.1).2.2 k.2)

theorem hasCirc_pairs {n : ℕ} (circuit : HasCirc F.dec n) (short : len F.Ct ≤ n) :
    HasCirc (pairs F E).dec (e + C.lam * C.lam * (5 * n + 2)) := by
  let In := E.Ct × ((Copy C × (Bool ⊕ F.X) → F2) × (Copy C × F.Q → G)) × (Copy C × F.Q → F2)
  let Both := In × (Copy C → F2 → F.Ct) × A
  have contents := E.circuit.comp_proj (f := fun p : In => (fun t => p.2.1.1 (t, .inl false), p.1)) (by fun_prop)
  have copy (t : Copy C) := (circuit.comp (HasCirc.prodMk
    (HasCirc.lookup (IsProj.hasCirc (s := 0) (f := fun p : Both => p.2.1 t) (by fun_prop))
      (IsProj.hasCirc (s := 0) (f := fun p : Both => p.1.2.1.1 (t, .inl true)) (by unfold Both In; fun_prop)))
    (IsProj.hasCirc (s := 0) (f := fun p : Both => ((fun a => p.1.2.1.1 (t, .inr a), fun k => p.1.2.1.2 (t, k)),
      fun k => p.1.2.2 (t, k))) (by unfold Both In; fun_prop)))).mono (t := 5 * n + 2) (by simp only [ZMod.card, len_F2]; omega)
  have collect : IsProj fun o : Copy C → (Bool → C.Key) × F.Selection =>
      (fun a : Copy C × (Bool ⊕ F.X) => Sum.elim (o a.1).1 (o a.1).2.1 a.2, fun k : Copy C × F.Q => (o k.1).2.2 k.2) := by
    refine .prodMk (.pi ?_) (by fun_prop)
    rintro ⟨t, b | a⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  exact (contents.share ((IsProj.id.snd.snd.hasCirc (s := 0)).prodMk (collect.comp_circ (.pi_const copy)))).mono (by simp)

end Format

/-- The side on which the claim is true, and the vector on that side, are uniform. -/
theorem law_open_side {Ω : Type} [Finite Ω] [Nonempty Ω] (v : (σ → K) → F2) (j : σ → K) :
    (law fun c : F2 × (σ → K) × Ω => (c.1 + v c.2.1, c.2.1 + when (c.1 + v c.2.1) j, c.2.2)) = unif _ := by
  refine law_bijective (Function.bijective_iff_has_inverse.2
    ⟨fun c => (c.1 + v (c.2.1 + when c.1 j), c.2.1 + when c.1 j, c.2.2), fun c => ?_, fun c => ?_⟩) <;>
  simp only [LinearBits.add_add_cancel_right]

namespace HiddenIndex
variable {J : Type} [Fintype J] {A : Str} {d n q : ℕ} (S : HiddenIndex C φ P (J × K) (.of (Bool → C.Key)) d n q)
  (sp : Splitting K σ d)

/-- The coins of a copy: the bit r, the vector w, and coins for the ciphertext on each side. -/
abbrev PairCoins : Type := F2 × (σ → K) × (F2 → S.Ω)

/-- The payload of a copy whose bit of the key is κ. -/
def pair (L : Combination K σ J) (j : σ → K) (e : F2) (B : Bool → C.Key) (Y : S.format.Labels) (z : K × (σ → K)) (κ : F2)
    (c : S.PairCoins) (s : F2) : S.format.Ct :=
  S.enc (sp.part L s (c.2.1 + when s j)) j (c.1 + s * (e + 1)) (fun b => when (cond b s κ) (B b)) Y (c.2.2 s) z

/-- **One copy.** If the claim is true, then the payload can be simulated from a uniform side and a uniform vector, without j. If it is
false, then for one value of r both ciphertexts are dummies. -/
theorem pair_secure (L : Combination K σ J) (z : K × (σ → K)) (low : DegLT (combine P L z.2) (2 * d)) :
    ∃ (witness : S.PairCoins → S.format.Witness) (write : S.PairCoins → (Bool → C.Key) × S.format.Selection → F2 → S.format.Ct),
    (∀ c a Y, S.format.dec (write c (a, S.format.select Y (witness c)) c.1, witness c, fun k => oracle φ P ((witness c).2 k)) =
      (a, S.format.select Y (witness c))) ∧
    (∀ j B Y κ, C.Near (2 * n) (law (S.pair sp L j (oracle φ (combine P L z.2) (z.1, j)) B Y z κ))
      (law fun c : S.PairCoins => write c (fun b => when (cond b c.1 κ) (B b), S.format.select Y (witness c)))) ∧
    ∀ j e, e ≠ oracle φ (combine P L z.2) (z.1, j) → ∀ B Y, ∃ ideal : F2 → S.PairCoins → F2 → S.format.Ct,
      (∀ κ, C.Near (2 * n) (law (S.pair sp L j e B Y z κ)) (law (ideal κ))) ∧ ∀ ω, ∃ r p, ∀ κ, ideal κ (r, ω) = p := by
  choose witness write opens near using fun s b => S.secure (sp.part L s b) z (sp.combine_part P L s b z.2 ▸ sp.low low s b)
  let v (j w : σ → K) := oracle φ (summand sp.weight 0 (combine P L z.2) w) (z.1, j)
  -- Replace each of the two ciphertexts by its simulation or its dummy.
  let ideal (j e) (B : Bool → C.Key) (Y κ) (c : S.PairCoins) (s : F2) :=
    if c.1 + v j c.2.1 = if e = oracle φ (combine P L z.2) (z.1, j) then s else 0 then write s (c.2.1 + when s j) (c.2.2 s)
      (fun b => when (cond b s κ) (B b), S.format.select Y (witness s (c.2.1 + when s j) (c.2.2 s))) else S.dummy (c.2.2 s)
  have replaced (j e B Y κ) : C.Near (2 * n) (law (S.pair sp L j e B Y z κ)) (law (ideal j e B Y κ)) := by
    refine Indist.law_prod fun r => Indist.law_prod fun w => ?_
    have claims (s : F2) : r + s * (e + 1) = oracle φ (combine P (sp.part L s (w + when s j)) z.2) (z.1, j) ↔
        r + v j w = if e = oracle φ (combine P L z.2) (z.1, j) then s else 0 := by
      rw [sp.combine_part]
      exact sp.claim_iff φ low (z.1, j) w r e s
    have side (s : F2) : C.Near n (law fun ω : S.Ω => S.pair sp L j e B Y z κ (r, w, fun _ => ω) s)
        (law fun ω : S.Ω => ideal j e B Y κ (r, w, fun _ => ω) s) :=
      (near s (w + when s j) j (r + s * (e + 1)) (fun b => when (cond b s κ) (B b)) Y).trans (m := 0)
        (.of_eq (law_congr fun ω => if_congr (claims s) rfl rfl))
    have both := (Cipher.Near.pi (Ω := fun _ => S.Ω) (Ω' := fun _ => S.Ω) side).mono (m := 2 * n) (by rw [ZMod.card])
    exact both
  refine ⟨fun c => witness c.1 c.2.1 (c.2.2 c.1), fun c m s => if c.1 = s then write c.1 c.2.1 (c.2.2 c.1) m else S.dummy (c.2.2 s),
    fun c a Y => by simp only [ite_true, opens], fun j B Y κ => (replaced j _ B Y κ).trans (m := 0) (.of_eq ?_), fun j e wrong B Y =>
    ⟨ideal j e B Y, replaced j e B Y, fun ω => ⟨1 + v j ω.1, fun s => S.dummy (ω.2 s), fun κ => ?_⟩⟩⟩
  · refine Eq.trans (law_congr fun c => funext fun s => ?_) (law_comp (law_open_side (v j) j) _)
    simp only [ideal, ite_true]
    split_ifs with side
    · rw [side]
    · rfl
  · simp only [ideal, ite_eq_right wrong, LinearBits.add_add_cancel_right, one_ne_zero, ite_false]

theorem small_pairs (E : Envelope C (F2 → S.format.Ct) A ((σ → K) × (F2 → S.Ω)) (C.t ^ 4 * (2 * n))) (pos : 0 < n) :
    (pairs S.format E).Small (C.t ^ 5 * n) (C.lam ^ 2 * q) := by
  have lam := C.lam_le
  have base := C.long_keys.trans lam
  obtain ⟨short, few_bits, few_queries, circuit⟩ := S.small
  refine ⟨E.short.trans (by monomial_bound base), ?_, ?_, (hasCirc_pairs S.format E circuit short).mono (by monomial_bound base)⟩
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    monomial_bound base
  · simpa [sq] using Nat.mul_le_mul_left (C.lam * C.lam) few_queries

include S sp in
/-- **Doubling the degree in j** multiplies the cost and the number of questions by small factors. -/
theorem double (pos : 0 < n) (short : len A ≤ n) : Nonempty (HiddenIndex C φ P J A (2 * d) (C.t ^ 5 * n) (C.lam ^ 2 * q)) := by
  have lam := C.lam_le
  have error : C.lam * C.lam * (2 * n) + C.t ^ 4 * (2 * n) ≤ C.t ^ 5 * n := by monomial_bound (C.long_keys.trans lam)
  obtain ⟨E⟩ : Nonempty (Envelope C (F2 → S.format.Ct) A ((σ → K) × (F2 → S.Ω)) _) :=
    envelope C (.of (F2 → S.format.Ct)) A _ (n := 2 * n) le_rfl (by omega) (by simpa using S.small.short) (by omega)
  refine ⟨{
    format := pairs S.format E
    small := S.small_pairs E pos
    Ω := E.Ξ
    enc := fun L j e a Y ξ z => E.enc ξ (fun t => S.pair sp L j e (fun b => Y.1 (t, .inl b))
      (fun a => Y.1 (t, .inr a), fun k => Y.2 (t, k)) z (E.keyBit ξ t) (E.coins ξ t), a)
    dummy := fun ξ => E.enc ξ 0
    affine := fun L j e a Y ξ => (E.affine ξ).comp (.prodMk (.pi fun t => .pi fun s => S.affine _ _ _ _ _ _) (.const a))
    secure := fun L z low => ?_ }⟩
  obtain ⟨witness, write, opens, simulated, dummies⟩ := S.pair_secure sp L z low
  refine ⟨fun ξ => (fun a => Sum.elim (fun b => cond b (E.coins ξ a.1).1 (E.keyBit ξ a.1)) (witness (E.coins ξ a.1)).1 a.2,
      fun k => (witness (E.coins ξ k.1)).2 k.2),
    fun ξ m => E.enc ξ (fun t => write (E.coins ξ t) (fun b => m.2.1 (t, .inl b), fun a => m.2.1 (t, .inr a), fun k => m.2.2 (t, k)), m.1),
    fun ξ a Y => ?_, fun j e a Y => ?_⟩
  · have copy (t) := opens (E.coins ξ t) (fun b => when (cond b (E.coins ξ t).1 (E.keyBit ξ t)) (Y.1 (t, .inl b)))
      (fun a => Y.1 (t, .inr a), fun k => Y.2 (t, k))
    simp only [Format.select] at copy
    simp only [Format.select, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, E.correct, copy]
    refine Prod.ext rfl (Prod.ext (funext ?_) rfl)
    rintro ⟨t, b | a⟩ <;> rfl
  · by_cases claim : e = oracle φ (combine P L z.2) (z.1, j)
    · have := (E.replace _ _ a fun t => simulated j (fun b => Y.1 (t, .inl b))
        (fun a => Y.1 (t, .inr a), fun k => Y.2 (t, k))).mono ((Nat.le_add_right ..).trans error)
      simp only [ite_eq_left claim]
      rw [claim]
      exact this
    · choose ideal near ignores using fun t => dummies j e claim (fun b => Y.1 (t, .inl b))
        (fun a => Y.1 (t, .inr a), fun k => Y.2 (t, k))
      have := ((E.replace _ ideal a near).trans (E.hides ideal a ignores)).mono error
      simp only [ite_eq_right claim]
      exact this

end HiddenIndex

/-- **Conditional ciphertexts that hide the index**, for every degree up to the size of the field. Each level multiplies the number of
terms in the combination by that size, and the lowest level is assumed to handle N terms. -/
theorem hiddenIndex {N y n q : ℕ} (keys : 2 * C.lam ≤ y) (le : y ≤ n)
    (lowest : ∀ (J : Type) [Fintype J] (A : Str), Fintype.card J ≤ N → len A ≤ y → Nonempty (HiddenIndex C φ P J A 1 n q)) :
    ∀ i ≤ h, ∀ (J : Type) [Fintype J] (A : Str), Fintype.card J * (2 ^ h) ^ i ≤ N → len A ≤ y →
      Nonempty (HiddenIndex C φ P J A (2 ^ i) ((C.t ^ 5) ^ i * n) ((C.lam ^ 2) ^ i * q))
  | 0, _, J, _, A, few, short => by simpa using lowest J A (by simpa using few) short
  | i + 1, room, J, _, A, few, short => by
    have lam := C.long_keys
    have t_pos : 0 < C.t := by have := C.lam_le; omega
    have n_pos : 0 < n := by omega
    obtain ⟨S⟩ := hiddenIndex keys le lowest i (by omega) (J × K) (.of (Bool → C.Key))
      (by rwa [Fintype.card_prod, K.card, mul_assoc, ← pow_succ']) (by simpa using keys)
    obtain ⟨sp⟩ := splitting K σ (i := i) room
    rw [pow_succ' 2, pow_succ' (_ ^ 5), pow_succ' (C.lam ^ 2), mul_assoc, mul_assoc]
    exact S.double sp (by positivity) ((short.trans le).trans (Nat.le_mul_of_pos_left _ (by positivity)))

end CircuitMinimization.Sums.Locks
