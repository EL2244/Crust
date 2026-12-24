import BlockCiphers.ShortWitnesses.KeysWithoutSampler.PadsWithHeaders
import BlockCiphers.ShortWitnesses.Summation.TwoOutcomesFromEncapsulation

/-! Builds locks for a point that is partly hidden, with keys from a given distribution. Each level doubles the
degree for which the lock is secure (`Secure.succH`), and `Leaves.labelsH` obtains the locks from given lowest
levels, with bounds on their size and advantage. -/

open scoped Classical

noncomputable section
namespace Pke.Kdm
open Finset

section
variable {lam r s h d D : ℕ} {δ ε : ℝ} {K : BinField h} {σ ρ J : Type} [Finite σ] [Finite ρ] [Fintype J] {A : Str}
  {φ : K →+ F2} {Ω' : Type} [Finite Ω'] [Nonempty Ω']

namespace Hid

/-- Adds one level, with keys of the form dk ω. -/
noncomputable def succH (H : Hid lam K σ ρ (J × K) (Word lam)) (κ : F2 → K → K)
    (pad : Key lam → (Fin r × F2 → H.T × Word lam) × A) (dk : Ω' → Key lam) : Hid lam K σ ρ J A where
  T := (H.succ κ pad).T
  X := (H.succ κ pad).X
  Q := (H.succ κ pad).Q
  Ξ := (Fin r → (ρ → K) × F2) × (Fin r → Ω') × (Fin r × F2 → H.Ξ × H.T × Word lam)
  op := (H.succ κ pad).op
  Ω := (Fin r → (ρ → K) × F2) × (Fin r → Ω') × (Fin r × F2 → H.Ω)
  src := (H.succ κ pad).src
  make ω := (H.succ κ pad).make (ω.1, fun t => dk (ω.2.1 t), ω.2.2)
  two := (H.succ κ pad).two
  affine _ := (H.succ κ pad).affine _

variable {H : Hid lam K σ ρ (J × K) (Word lam)} {κ : F2 → K → K}
  (pad : Key lam → (Fin r × F2 → H.T × Word lam) × A) (dk : Ω' → Key lam)

omit [Fintype J] in
theorem small_succH {pad : Key lam → (Fin r × F2 → H.T × Word lam) × A} (dk : Ω' → Key lam) {S g C : ℕ}
    (h : (H.succ κ pad).Small S g C) : (H.succH κ pad dk).Small S g C := ⟨h.1, h.2, h.3, h.4⟩

omit [Fintype J] in
/-- When the two strings of some instance are both uniform, all the rest is hidden by the pad of the key
of that instance. -/
theorem pseudorandom_padsH (hpad : Pseudorandom s ε fun ω => pad (dk ω))
    (z : Fin r × F2 → Ω' → H.Ξ × H.T × Word lam → H.T × Word lam) (t₀ : Fin r)
    (hz : ∀ b k c, z (t₀, b) k c = c.2) :
    Pseudorandom s ε fun q : (Fin r → Ω') × (Fin r × F2 → H.Ξ × H.T × Word lam) =>
      (fun p => z p (q.1 p.1) (q.2 p), 0) + H.pads pad fun t => dk (q.1 t) := by
  let own (k : Ω') (p : Fin r × F2) : H.T × Word lam := if p.1 = t₀ then (pad (dk k)).1 p else 0
  let move (q : ((Fin r → Ω') × (Fin r × F2 → H.Ξ × H.T × Word lam)) × Ω') :=
    ((q.1.1, fun p => ((q.1.2 p).1, (q.1.2 p).2 + own q.2 p)), q.2)
  have inv : Function.Involutive move := fun q => by simp only [move, add_assoc, LinearBits.add_self, add_zero]
  let rest (k : Fin r → Ω') : (Fin r × F2 → H.T × Word lam) × A :=
    ∑ t ∈ univ.erase t₀, (fun p => if p.1 = t then 0 else (pad (dk (k t))).1 p, (pad (dk (k t))).2)
  have := Pseudorandom.mix fun q : (Fin r → Ω') × (Fin r × F2 → H.Ξ × H.T × Word lam) =>
    hpad.const_add ((fun p => z p (q.1 p.1) (q.2 p), 0) + rest q.1)
  rw [Pseudorandom, ← law_comp (isPart_update t₀).fst.law_set, ← law_comp (law_bijective inv.bijective)]
  refine (Indist.of_eq (law_congr fun ⟨⟨k, c⟩, k₀⟩ => ?_)).trans this |>.mono le_rfl (zero_add _).le
  have split : H.pads pad (fun t => dk (Function.update k t₀ k₀ t)) =
      rest k + (fun p => if p.1 = t₀ then 0 else (pad (dk k₀)).1 p, (pad (dk k₀)).2) := by
    rw [pads, ← sum_erase_add _ _ (mem_univ t₀), Function.update_self]
    exact congrArg (· + _) (sum_congr rfl fun t ht => by rw [Function.update_of_ne (ne_of_mem_erase ht)])
  simp only [move, split, add_assoc]
  rw [add_left_comm, add_left_comm _ (rest k)]
  refine congrArg _ (Prod.ext (funext fun ⟨t, b⟩ => ?_) rfl)
  by_cases e : t = t₀
  · subst e; simp [hz, own]
  · simp [e, own]

variable {P : (σ ⊕ ρ → K) → K} {F : Comb K ρ J}
variable (S : ∀ s b, H.Sim fun x q => ∑ j, (F.half κ s b).coef j * P (H.point x q j))

noncomputable def succSimH : (H.succH κ pad dk).Sim fun x q => ∑ j, F.coef j * P ((H.succH κ pad dk).point x q j) where
  wit ξ := (succSim pad S).wit (ξ.1, fun t => dk (ξ.2.1 t), ξ.2.2)
  sim ξ := (succSim pad S).sim (ξ.1, fun t => dk (ξ.2.1 t), ξ.2.2)
  mask ξ := (succSim pad S).mask (ξ.1, fun t => dk (ξ.2.1 t), ξ.2.2)
  shift _ := (succSim pad S).shift _
  opens _ Y := (succSim pad S).opens _ Y

theorem law_run_succSimH (Y : (H.succH κ pad dk).X.Mat lam) (Φ : (ρ → K) → K) (u : ρ → K) :
    law ((succSimH pad dk S).run Y) = law fun ξ : (Fin r → (ρ → K) × F2) × (Fin r → Ω') × _ =>
      ideal pad S (fun p => side κ φ Φ u (ξ.1 p.1).1 (ξ.1 p.1).2 = p.2) (fun p => base p.2 (ξ.1 p.1).1 u) Y
        (fun t => dk (ξ.2.1 t), ξ.2.2) :=
  (law_comp (law_pair_unif (law_pi_unif fun _ => law_base_side (φ := φ) κ Φ u) fun _ => law_id) _).symm.trans
    (law_congr fun ξ => run_succSim pad S Y _ (fun p => base p.2 (ξ.1 p.1).1 u) (fun _ => rfl)
      (fun t => dk (ξ.2.1 t), ξ.2.2))

theorem Secure.succH {pad : Key lam → (Fin r × F2 → H.T × Word lam) × A} {dk : Ω' → Key lam} (hH : H.Secure φ D d s δ)
    (hκ : IsSplit κ d) (hpad : Pseudorandom s ε fun ω => pad (dk ω)) (small : 1 / 2 ^ r ≤ ε) :
    (H.succH κ pad dk).Secure φ D (2 * d) s (2 * r * δ + 2 * ε) := fun P hP F y hF => by
  choose S hS using fun s b => hH P hP (F.half κ s b) y (F.eval_half κ s b P y ▸ (hκ ρ _ hF).1 s b)
  refine ⟨succSimH pad dk S, fun u e Y => ?_⟩
  let o (v : (ρ → K) × F2) : F2 := side κ φ (F.eval P y) u v.1 v.2
  have replace (good : F2 → F2 → Prop) [∀ a s, Decidable (good a s)]
      (iff : ∀ a s, a = s * (1 + e + φ (F.eval P y u)) ↔ good a s) :
      (law fun ω => (H.succH κ pad dk).make ω P F u e Y y) ≈[s, 2 * r * δ]
        law fun ξ : (Fin r → (ρ → K) × F2) × (Fin r → Ω') × _ =>
          ideal pad S (fun p => good (o (ξ.1 p.1)) p.2) (fun p => base p.2 (ξ.1 p.1).1 u) Y (fun t => dk (ξ.2.1 t), ξ.2.2) := by
    refine Indist.law_prod fun v => Indist.law_prod fun k => ?_
    have call (p : Fin r × F2) := hS p.2 (base p.2 (v p.1).1 u) (u + base p.2 (v p.1).1 u)
      ((v p.1).2 + p.2 * (e + 1)) fun a => Y (p.1, .inr a)
    simp only [Comb.eval_half, hκ.claim_iff φ hF, iff] at call
    have := (Indist.pi fun p => (call p).pick fun o => Y (p.1, .inl o) (o.elim p.2 (dk (k p.1)))).map_shift
      (f := fun c => (c, 0) + H.pads pad fun t => dk (k t)) (by fun_prop)
    exact this.mono le_rfl (by simp [mul_comm])
  refine ⟨fun g => ?_, fun g => ?_⟩
  · have : 1 + e + φ (F.eval P y u) = 1 := by rw [g, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    exact law_run_succSimH (φ := φ) pad dk S Y (F.eval P y) u ▸
      (replace (· = ·) fun a s => by rw [this, mul_one]).mono le_rfl (by linarith [hpad.nonneg])
  · have : 1 + e + φ (F.eval P y u) = 0 := by rw [← F2.add_one_eq_of_ne g]; generalize φ _ = a; decide +revert
    refine (replace (fun a _ => a = 0) fun a s => by rw [this, mul_zero]).trans ?_
    have sides : (law fun (v : Fin r → (ρ → K) × F2) t => o (v t)) = unif _ := law_pi_unif fun _ =>
      (law_comp (law_base_side κ (F.eval P y) u) Prod.snd).trans (law_snd fun a => a)
    have rare : ((unif _).pr fun v : Fin r → (ρ → K) × F2 => (fun t => o (v t)) = 0) ≤ ε :=
      (pr_eq_of_unif sides 0).trans_le (by simpa using small)
    rw [← law_id, ← law_snd (Ξ := Fin r → (ρ → K) × F2)]
    refine two_mul ε ▸ Indist.law_prod_bad hpad.nonneg rare fun v hv => ?_
    obtain ⟨t₀, ht⟩ := Function.ne_iff.1 hv
    exact pseudorandom_padsH pad dk hpad (fun p k c => (S p.2 (base p.2 (v p.1).1 u)).pick (o (v p.1) = 0)
      (fun a => Y (p.1, .inr a)) (fun o => Y (p.1, .inl o) (o.elim p.2 (dk k))) c) t₀ fun b k c => ite_eq_right ht

end Hid
end

/-- The higher levels, built on given lowest levels. Here t' bounds both the cost of one bit of a pad and
the key length. -/
theorem Hid.Leaves.exists_hidH {lam r s M t t' h N S g : ℕ} {ε : ℝ} {K : BinField h} {φ : K →+ F2} {σ ρ : Type}
    [Finite σ] [Finite ρ] {k : Sides} (leaves : Hid.Leaves lam σ ρ k φ s ε (N ^ h) S g t') (sec : SecH lam s ε M t)
    (ht : t ≤ t') (key : lam + 1 ≤ t') (b : Bound r h N) (small : 1 / 2 ^ r ≤ ε) (word : (lam + 1) * (lam + 1) ≤ S)
    (one : 1 ≤ g) (le : g ≤ S) {i : ℕ} (hi : i < h) (J : Type) [Fintype J] (A : Str)
    (hJ : Fintype.card J * N ^ (i + 1) ≤ N ^ h) (fits : N ^ (8 * (i + 1)) * S + len A ≤ M) :
    ∃ H : Hid lam K σ ρ J A, H.Small (N ^ (8 * i + 7) * S) (N ^ (8 * (i + 1)) * g)
      ((N ^ (8 * i + 7) * S + 2 * N * len A) * t') ∧ H.X.HasSides k ∧
        H.Secure φ (2 ^ h) (2 ^ (i + 1)) s ((N ^ (8 * (i + 1)) * g : ℕ) * ε) := by
  have two := b.two_le
  have nonneg := sec.nonneg
  have grow {k l : ℕ} (hkl : k ≤ l) (a : ℕ) : N ^ k * a ≤ N ^ l * a :=
    Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by omega) hkl)
  have terms : Fintype.card (J × K) * N ^ i ≤ N ^ h := by
    rw [Fintype.card_prod, K.card, mul_assoc]
    exact le_trans (Nat.mul_le_mul_left _ (pow_succ' N i ▸ Nat.mul_le_mul_right _ b.field)) hJ
  obtain ⟨H, hH, sides, secure⟩ : ∃ H : Hid lam K σ ρ (J × K) (Hid.Word lam),
      H.Small (N ^ (8 * i) * S) (N ^ (8 * i) * g) (N ^ (8 * i) * S * t') ∧ H.X.HasSides k ∧
        H.Secure φ (2 ^ h) (2 ^ i) s ((N ^ (8 * i) * g : ℕ) * ε) := by
    cases i with
    | zero => simpa using leaves (J × K) (by simpa using terms)
    | succ i =>
      have len_word : len (Hid.Word lam) ≤ S := by simpa using (Nat.mul_le_mul_left _ lam.le_succ).trans word
      have twice (k a : ℕ) : 2 * (N ^ k * a) ≤ N ^ (k + 1) * a := by rw [pow_succ', mul_assoc]; gcongr
      obtain ⟨H, hH, secure⟩ := leaves.exists_hidH sec ht key b small word one le (i := i) (by omega) (J × K)
        (Hid.Word lam) terms (by
          linarith [twice (8 * (i + 1)) S, grow (show 8 * (i + 1) + 1 ≤ 8 * (i + 1 + 1) by omega) S,
            grow (8 * (i + 1)).zero_le S, Nat.zero_le (len A)])
      refine ⟨H, hH.mono (grow (by omega) S) le_rfl (Nat.mul_le_mul_right _ ?_), secure⟩
      linarith [twice (8 * i + 7) S, twice 1 S, grow (show 1 + 1 ≤ 8 * i + 7 by omega) S,
        grow (show 8 * i + 7 + 1 ≤ 8 * (i + 1) by omega) S, Nat.mul_le_mul_left (2 * N) len_word]
  have word' := word.trans ((one_mul S).ge.trans (grow (8 * i).zero_le S))
  have next {c : ℕ} (hc : c ≤ N ^ 8) (a : ℕ) : c * (N ^ (8 * i) * a) ≤ N ^ (8 * (i + 1)) * a :=
    (Nat.mul_le_mul_right _ hc).trans_eq (by ring)
  obtain ⟨κ, hκ⟩ := exists_isSplit K hi
  obtain ⟨Ω', _, _, dk, pad, hpad, circ⟩ := sec.pads (.of ((Fin r × F2 → H.T × Hid.Word lam) × A)) (by
    have := (Hid.len_succ b hH word').trans (next (by monomial_bound two) S)
    rw [len_prod]
    omega)
  have count : 2 * r * (N ^ (8 * i) * g) + 2 ≤ N ^ (8 * (i + 1)) * g := by
    have : 1 ≤ N ^ (8 * i) * g := one.trans ((one_mul g).ge.trans (grow (8 * i).zero_le g))
    calc _ ≤ 2 * (r + 1) * (N ^ (8 * i) * g) := by linarith
      _ ≤ 2 * N * (N ^ (8 * i) * g) := by gcongr; exact b.key
      _ ≤ _ := next (by monomial_bound two) g
  refine ⟨H.succH κ pad dk, (Hid.small_succH dk (Hid.succ_small κ b hH (circ.mono ht) key word' (Nat.mul_le_mul_left _ le))).mono
    (le_of_eq (by ring)) (next (by monomial_bound two) g) (le_of_eq (by ring)), H.hasSides_succ κ pad sides,
    pow_succ' 2 i ▸ (secure.succH hκ hpad small).mono ?_⟩
  calc _ = (2 * r * (N ^ (8 * i) * g) + 2 : ℕ) * ε := by push_cast; ring
    _ ≤ _ := by gcongr

namespace Hid
variable {lam s h d D : ℕ} {δ : ℝ} {K : BinField h} {σ ρ : Type} [Finite σ] [Finite ρ] {A : Str}

/-- Lowest levels yield locks, with r instances at every level. -/
theorem Leaves.labelsH {r M t N S₀ g₀ S g : ℕ} {ε : ℝ} {φ : K →+ F2} {k : Sides}
    (leaves : Leaves lam σ ρ k φ s ε (N ^ h) S₀ g₀ t) (sec : SecH lam s ε M t) (pos : 1 ≤ h) (b : Bound r h N)
    (small : 1 / 2 ^ r ≤ ε) (word : (lam + 1) * (lam + 1) ≤ S₀) (one : 1 ≤ g₀) (le : g₀ ≤ S₀)
    (hg : N ^ (9 * h) * g₀ ≤ g)
    (hS : (len A + len (σ ⊕ ρ → K) + lam) ^ 12 * (N ^ (9 * h) * S₀) * t ≤ S) (hM : S ≤ M) :
    Labels k lam s ε K σ ρ A φ g S := by
  have nonneg := sec.nonneg
  have two := b.two_le
  have short : len (σ → K) ≤ len (σ ⊕ ρ → K) := by
    have := Fintype.ofFinite σ
    have := Fintype.ofFinite ρ
    simp [add_mul]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' pos
  have grow {k l : ℕ} (hkl : k ≤ l) {a a' : ℕ} (ha : a ≤ a') : N ^ k * a ≤ N ^ l * a' :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hkl) ha
  have twice {a a' c : ℕ} (hc : c ≤ N) (ha : a ≤ a') : c * (N ^ (8 * (i + 1)) * a) ≤ N ^ (9 * (i + 1)) * a' :=
    (Nat.mul_le_mul_right _ hc).trans (by rw [← mul_assoc, ← pow_succ']; exact grow (by omega) ha)
  generalize len (σ ⊕ ρ → K) = L at *
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = N ^ (9 * (i + 1)) * S₀ := ⟨_, rfl⟩
  have hN : N ≤ Z := by simpa [hZ] using grow (show 1 ≤ 9 * (i + 1) by omega) (one.trans le)
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = 8 * (Z + Z + len A + lam + 1) + (Z + 2 * N * (len A + lam)) * ((lam + 1) * t) :=
    ⟨_, rfl⟩
  have size : S₁ * (2 * L + 1) ≤ S := by
    obtain ⟨hA, hL, key, two, pos⟩ : len A ≤ len A + L + lam ∧ L ≤ len A + L + lam ∧ lam ≤ len A + L + lam ∧
      2 ≤ len A + L + lam ∧ 0 < Z := by have := sec.two_le; omega
    calc _ ≤ (8 * (Z + Z + len A + lam + 1) * t + (Z + 2 * N * (len A + lam)) * ((lam + 1) * t)) * (2 * L + 1) :=
          hS₁ ▸ Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ sec.one_le) _)
      _ = (8 * (Z + Z + len A + lam + 1) + (Z + 2 * N * (len A + lam)) * (lam + 1)) * (2 * L + 1) * t := by ring
      _ ≤ _ := le_trans (Nat.mul_le_mul_right t (by monomial_bound two)) (hZ ▸ hS)
  have size' : S₁ ≤ S := (Nat.le_mul_of_pos_right _ (by omega)).trans size
  have cost : t ≤ (lam + 1) * t := Nat.le_mul_of_pos_left _ lam.succ_pos
  have keys : len (Str.of (A × Key lam)) = len A + lam := by simp
  obtain ⟨H, hH, sides, secure⟩ := Leaves.exists_hidH (t' := (lam + 1) * t)
    (fun J _ hJ => (leaves J hJ).imp fun _ h => ⟨h.1.mono le_rfl le_rfl (by gcongr), h.2⟩) sec cost
    (Nat.le_mul_of_pos_right _ sec.one_le) b small word one le i.lt_succ_self Unit (.of (A × Key lam)) (by simp)
    (by have := hZ ▸ grow (show 8 * (i + 1) ≤ 9 * (i + 1) by omega) (le_refl S₀); omega)
  have top := hZ ▸ grow (show 8 * i + 7 ≤ 9 * (i + 1) by omega) (le_refl S₀)
  have lock := H.lock_small (S' := S₁) (hH.mono top le_rfl (C' := (Z + 2 * N * (len A + lam)) * ((lam + 1) * t))
    (by rw [keys]; gcongr)) (by have := hZ ▸ twice b.bits le; omega)
  have hT := lock.len_T
  obtain ⟨ev, circ, all⟩ := exists_affine_eval (σ → K) H.lock.T
  have consts : len (Idx H.lock.T → Option (Idx (σ → K)) → F2) ≤ S := by
    simp only [len_fun, card_idx, Fintype.card_option, len_F2, mul_one]
    exact le_trans (by gcongr; omega) size
  have count := (twice two (le_refl g₀)).trans hg
  refine ⟨H.lock, 0, .of _, ev, lock.mono size' size' (by omega), H.hasSides_lock sides, consts,
    circ.mono (le_trans (by gcongr) size), fun P hP => ?_⟩
  choose cst hcst using fun ω j a Y => all _ (H.isAffine_lockMake P ω j a Y)
  refine ⟨_, inferInstance, inferInstance, cst, fun y => (secure.lock H hP y).imp fun I hI j a Y => ?_⟩
  simp only [hcst]
  refine (hI j a Y).mono le_rfl ?_
  rw [← mul_assoc]
  gcongr
  exact_mod_cast count

end Hid

end Pke.Kdm
