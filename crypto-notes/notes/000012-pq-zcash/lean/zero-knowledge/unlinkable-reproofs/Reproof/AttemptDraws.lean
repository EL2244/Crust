import Reproof.AttemptsFixedKey
/-! The attempt bound under the hypothesis Draws. -/
open Finset Classical
noncomputable section
namespace Reproofs
open Law

theorem game_two {X W Ans : Type} {R : X → W → Prop} (Adv : Adversary (Request R) Ans)
    {O : X → W → Law Ans} {D : X → Law Ans} {ε : ℝ} (h0 : 0 ≤ ε)
    (h : ∀ x w, R x w → DV (O x w) (D x) ε) (Q : ℕ) :
    adv (game Adv O Q false) (game Adv O Q true) ≤ Real.sqrt (2 * (Q * ε)) :=
  adv_two (game_adv Adv h0 h Q false) (game_adv Adv h0 h Q true)

variable {X W Ω Msg C J A V Z P : Type} [AddCommGroup A] [AddCommGroup V] [Fintype J]
  (I : IOP X W Ω Msg C J A) (K : Compiler X Msg C J A V Z P) {m R : ℝ}

omit [Fintype J] in
variable {I K} in
theorem Draws.m_nonneg [Finite A] (h : Draws I K m) : 0 ≤ m := (K.salt.nonneg 0).trans (h.salt 0)

variable {I K} in
theorem Draws.unifLeaf [Fintype A] (h : Draws I K m) (τ) : UnifLeaf I {K with key := τ} :=
  h.shift.elim (unifLeaf_shift I {K with key := τ}) fun g => unifLeaf_first I _ g.1 g.2

variable [Finite A] [Finite Z]
theorem wi_kl_bound' (pwi : I.PWI K.Good) (hD : Draws I K m) (hR : AttemptsLe I K R) :
    ∃ D : X → Law _, ∀ x w, I.R x w →
      DV (proveAll I K x w) (D x) (R * Fintype.card J * (Nat.card Z * m)) := by
  have := Fintype.ofFinite A
  rw [mul_assoc]; exact wi_kl_bound I K pwi (hD.unifLeaf K.key) hD.key hD.salt hR

theorem attempt_law (pwi : I.PWI K.Good) (hD : Draws I K m) : ∃ D : X → Law _, ∀ x w, I.R x w →
    DV (K.key.bind fun T => attemptT I K T x w) (D x) (Fintype.card J * (Nat.card Z * m)) := by
  have := Fintype.ofFinite A
  refine ⟨fun x => if h : ∃ w, I.R x w then K.key.bind fun T => idealT I K T x h.choose
    else ret (0, [], fun _ => none, none), fun x w hw => ?_⟩
  have h : ∃ w, I.R x w := ⟨w, hw⟩
  simp only [h, dite_true, ← ideal_free I K pwi hw h.choose_spec]
  exact (DV.bindR K.key fun T _ => attempt_dv I K (hD.unifLeaf K.key) hw T).mono
    (sum_del hD.key _ _ hD.salt)

theorem wi_shared_key' (pwi : I.PWI K.Good) (hD : Draws I K m) (h0 : J → A × V → Z)
    (hh : ∀ x, K.h x = h0) (Adv : (V →+ A) → Adversary (Request I.R) _) (Q : ℕ) :
    adv (K.key.bind fun T => game (Adv T) (proveAll I {K with key := ret T}) Q false)
      (K.key.bind fun T => game (Adv T) (proveAll I {K with key := ret T}) Q true)
      ≤ Real.sqrt (2 * (Q * (K.cap * (Fintype.card J * (Nat.card Z * m))))) := by
  have := Fintype.ofFinite A
  exact wi_shared_key I K pwi (fun T => hD.unifLeaf _) hD.key hD.salt h0 hh Adv Q
end Reproofs
