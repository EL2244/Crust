import BlockCiphers.ShortWitnesses.Summation.HiddenPointSimulator

/-! Bounds the lengths and the opening circuit of the next level of encapsulation at a partly hidden point
(`Hid.succ_small`). The bound on lengths grows by a factor N^7 and that on the number of values by N^2,
independently of the key length, where N bounds the repetitions and the order of the field. -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

open Finset

namespace Hid

variable {lam r h N S g t C : ℕ} {K : BinField h} {σ ρ J : Type} [Finite σ] [Finite ρ] {A : Str}
  (H : Hid lam K σ ρ (J × K) (Word lam)) (κ : F2 → K → K) {pad : Key lam → (Fin r × F2 → H.T × Word lam) × A}

theorem hasCirc_pads (hpad : LocalCirc pad t) :
    HasCirc (H.pads pad) (r * ((len (Fin r × F2 → H.T × Word lam) + len A) * (t + 1))) := by
  have term (i : Fin r) : HasCirc (fun k : Fin r → Key lam =>
      (((fun p => if p.1 = i then 0 else (pad (k i)).1 p, (pad (k i)).2)) : (Fin r × F2 → H.T × Word lam) × A)) _ :=
    IsProj.comp_circ (g := fun m : (Fin r × F2 → H.T × Word lam) × A =>
      (fun p : Fin r × F2 => if p.1 = i then 0 else m.1 p, m.2)) (by fun_prop)
      (hpad.hasCirc.comp_proj (.apply i))
  refine (HasCirc.sum univ fun i _ => term i).mono (le_of_eq ?_)
  rw [card_univ, Fintype.card_fin, len_prod]
  ring

theorem hasCirc_openCall (b : Bound r h N) (hH : HasCirc H.op C) : HasCirc (H.openCall κ)
    (2 * (C + Fintype.card H.Q * N + len (Word lam) + 1 + 2 * ((lam + 1 + Fintype.card H.X.X) * lam))) := by
  have fixed (s : F2) : HasCirc
      (fun p : (F2 → H.T × Word lam) × (Option (Fin lam) ⊕ H.X.X → F2) × (K × H.Q → K) =>
        let m := H.op ((p.1 s).1, fun a => p.2.1 (.inr a), fun q => ∑ θ, κ s θ * p.2.2 (θ, q))
        Sum.elim ((p.1 s).2 + m.1) m.2) (C + Fintype.card H.Q * N + len (Word lam)) := by
    have values : HasCirc (fun v : K × H.Q → K => fun q => ∑ θ, κ s θ * v (θ, q)) _ :=
      .pi_const fun q => ((hasCirc_comb (κ s)).mono b.comb).comp_proj (f := fun (v : K × H.Q → K) θ => v (θ, q))
        (by fun_prop)
    have unmask : HasCirc (fun p : Word lam × Word lam × (H.X.X → Key lam) => (p.1 + p.2.1, p.2.2))
        (0 + 0 + len (Word lam) + 0) :=
      .prodMk (.add (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))) (IsProj.hasCirc (by fun_prop))
    refine (((IsProj.id.fst.sumElim IsProj.id.snd).comp_circ unmask).comp
      (.prodMk (s := 0) (IsProj.hasCirc ?_) (hH.comp (.prodMk (s := 0) (IsProj.hasCirc ?_)
        (.prodMk (s := 0) (IsProj.hasCirc ?_) (values.comp_proj IsProj.id.snd.snd)))))).mono (by omega)
    all_goals fun_prop
  refine (HasCirc.cases (t := 0) (IsProj.hasCirc ?_) fixed).mono (le_of_eq ?_)
  · fun_prop
  · simp

variable {H}

theorem len_succ (b : Bound r h N) (hH : H.Small S g C) (word : (lam + 1) * (lam + 1) ≤ S) :
    len (Fin r × F2 → H.T × Word lam) ≤ 4 * N * S := by
  have := b.key.le
  have := hH.len_T
  calc len (Fin r × F2 → H.T × Word lam) = r * 2 * (len H.T + (lam + 1) * lam) := by simp
    _ ≤ N * 2 * (S + S) := by gcongr; exact (Nat.mul_le_mul_left _ lam.le_succ).trans word
    _ = _ := by ring

/-- The growth of the sizes is independent of the key length. -/
theorem succ_small (b : Bound r h N) (hH : H.Small S g (S * t)) (hpad : LocalCirc pad t) (ht : lam + 1 ≤ t)
    (word : (lam + 1) * (lam + 1) ≤ S) (hg : g ≤ S) :
    (H.succ κ pad).Small (N ^ 7 * S) (N ^ 2 * g) ((N ^ 7 * S + 2 * N * len A) * t) := by
  have hT := len_succ b hH word
  have ⟨two, key, hn, _⟩ := b
  have hX := hH.card_X
  have hQ := hH.card_Q
  have lam_le : lam + 1 ≤ S := (Nat.le_mul_self _).trans word
  have const {k : ℕ} (hk : k ≤ 2) : 32 * N ^ k * S ≤ N ^ 7 * S :=
    Nat.mul_le_mul_right S ((le_pow_add 5 two le_rfl).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have linear : 4 * N * S ≤ N ^ 7 * S := le_trans (by rw [pow_one]; gcongr; norm_num) (const one_le_two)
  refine ⟨hT.trans linear, ?_, ?_, ?_⟩
  · calc _ = r * (lam + 1 + Fintype.card H.X.X) := (Fintype.card_prod ..).trans (by simp)
      _ ≤ N * (S + S) := by gcongr
      _ ≤ _ := by linarith [Nat.zero_le (N * S)]
  · calc _ = r * (2 ^ h * Fintype.card H.Q) := (Fintype.card_prod ..).trans (by simp [K.card])
      _ ≤ N * (N * g) := by gcongr
      _ = _ := by ring
  · have calls : HasCirc (fun (p : (Fin r × F2 → H.T × Word lam) ×
        (Fin r × (Option (Fin lam) ⊕ H.X.X) → F2) × (Fin r × K × H.Q → K)) (i : Fin r) =>
        H.openCall κ (fun s => p.1 (i, s), fun o => p.2.1 (i, o), fun q => p.2.2 (i, q))) _ :=
      .pi_const fun i => (H.hasCirc_openCall κ b hH.op_circ).comp_proj (by fun_prop)
    have unmask : HasCirc (fun p : ((Fin r × F2 → H.T × Word lam) × (Fin r × (Option (Fin lam) ⊕ H.X.X) → F2) ×
        (Fin r × K × H.Q → K)) × (Fin r × F2 → H.T × Word lam) × A => (p.1.1 + p.2.1, p.1.2))
        (0 + 0 + len (Fin r × F2 → H.T × Word lam) + 0) :=
      .prodMk (.add (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))) (IsProj.hasCirc (by fun_prop))
    have out : IsProj fun v : A × (Fin r → Option (Fin lam) ⊕ H.X.X → Key lam) =>
        (v.1, fun a : Fin r × (Option (Fin lam) ⊕ H.X.X) => v.2 a.1 a.2) := by fun_prop
    refine (((H.hasCirc_pads hpad).comp_proj ?_).share
      (out.comp_circ ((IsProj.id.snd.snd.hasCirc (s := 0)).prodMk (calls.comp unmask)))).mono ?_
    · fun_prop
    have word : len (Word lam) ≤ S := by simpa using (Nat.mul_le_mul_left _ lam.le_succ).trans word
    refine le_trans ?_ (Nat.mul_le_mul_right t (Nat.add_le_add_right (const le_rfl) _))
    rw [Fintype.card_fin]
    grw [hT, hQ, hg, hX, word, lam_le, key.le, (lam.le_succ.trans ht : lam ≤ t)]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
    obtain ⟨S, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ S by omega)
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ N by omega)
    ring_nf
    omega

end Hid

/-- The higher levels, built on given lowest levels. Here t' bounds both the cost of one bit of a pad and
the key length. -/
theorem Hid.Leaves.exists_hid {lam r s M t t' h N S g : ℕ} {ε : ℝ} {K : BinField h} {φ : K →+ F2} {σ ρ : Type}
    [Finite σ] [Finite ρ] {k : Sides} (leaves : Hid.Leaves lam σ ρ k φ s ε (N ^ h) S g t') (sec : Sec lam s ε M t)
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
      obtain ⟨H, hH, secure⟩ := leaves.exists_hid sec ht key b small word one le (i := i) (by omega) (J × K)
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
  obtain ⟨pad, hpad, circ⟩ := sec.pads (.of ((Fin r × F2 → H.T × Hid.Word lam) × A)) (by
    have := (Hid.len_succ b hH word').trans (next (by monomial_bound two) S)
    rw [len_prod]
    omega)
  have count : 2 * r * (N ^ (8 * i) * g) + 2 ≤ N ^ (8 * (i + 1)) * g := by
    have : 1 ≤ N ^ (8 * i) * g := one.trans ((one_mul g).ge.trans (grow (8 * i).zero_le g))
    calc _ ≤ 2 * (r + 1) * (N ^ (8 * i) * g) := by linarith
      _ ≤ 2 * N * (N ^ (8 * i) * g) := by gcongr; exact b.key
      _ ≤ _ := next (by monomial_bound two) g
  refine ⟨H.succ κ pad, (Hid.succ_small κ b hH (circ.mono ht) key word' (Nat.mul_le_mul_left _ le)).mono
    (le_of_eq (by ring)) (next (by monomial_bound two) g) (le_of_eq (by ring)), H.hasSides_succ κ pad sides,
    pow_succ' 2 i ▸ (secure.succ hκ hpad small).mono ?_⟩
  calc _ = (2 * r * (N ^ (8 * i) * g) + 2 : ℕ) * ε := by push_cast; ring
    _ ≤ _ := by gcongr

end Pke.Kdm
