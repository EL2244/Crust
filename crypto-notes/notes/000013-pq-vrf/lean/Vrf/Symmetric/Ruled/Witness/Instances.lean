import Vrf.Symmetric.Ruled.Main
import Vrf.Symmetric.Quantum.Witness.Controls
import Vrf.Vole.Sound.Witness.Real
/-! # One scheme meets the premises of uniqueness, correctness and secrecy, and broken schemes lose the games of correctness -/
noncomputable section
namespace Vrf.Symmetric.Ruled.Witness
open Classical Vrf.Core Vole Qrom AsconVrf Fintype
open Common hiding beside right
open Quantum.Witness (In Record long sizes finite_st finite_pt)

/-- After 2^32 quantum queries in sequence a fork has chance below 2^-61. After these and 2^64 requests among any users, a gap has
chance below 2^-1200. A new key fails at a fixed input with chance below 2^-1299. -/
def Small {Q : Type} {R : Q → Type} (S : Scheme Q R) (E : Env Q R) : Prop :=
  (∀ A, Counted all all 1 (2 ^ 32) (2 ^ 32) 0 (A ()) → S.forks E A ≤ 1 / 2 ^ 61) ∧
  (∀ U due A, (∀ k, Counted Sum.isLeft Sum.isLeft 1 (2 ^ 32) (2 ^ 32) 0 (A k)) → Sends Sum.isLeft A (2 ^ 64) →
    (S.system U).chance E (Scheme.gaps U due) A ≤ 1 / 2 ^ 1200) ∧ ∀ x a, S.gapAt E x a ≤ 1 / 2 ^ 1299
/-- At nine trees and 112 bits, with a key for the coins, the statement as the salt and a running transcript: the scheme of Runs. -/
def Runs : Prop := ∃ (_ : Fintype (St In)) (_ : Fintype Record),
  let L := form In (Crt.even 9 112) 136 long (.keyed () 0) (.direct (.refl _))
  L.G.Exact ∧ Finite (Pt (S := L.S) L.R L.X) ∧ L.co.Underived ∧ ∃ e, Small ((withKey In _ 136 long L.co L.sa (running (S := L.S) L.R L.X e) e rfl).scheme.hashed _)
    (withOuter In (hashWorld In _ 136 long))
/-- The same with a hashed salt and digests: a scheme of Digests. -/
def Digests : Prop := let L := form In (Crt.even 9 112) 136 sizes (.keyed () 0) .hashed
  L.G.Exact ∧ Finite (Pt (S := L.S) L.R L.X) ∧ L.co.Underived ∧ L.z.covers ∧
    Small ((withKey In _ 136 sizes L.co L.sa (digests (S := L.S) L.R L.X) id rfl).scheme.hashed _) (withOuter In (hashWorld In _ 136 sizes))
theorem gapAt_eq {Q : Type} {R : Q → Type} (S : Scheme Q R) (E : Env Q R) (x a) : S.gapAt E x a =
    (S.system (S.lasting 1)).chance E (Scheme.gaps _ fun _ _ => True) fun _ => pure (0, x, a) := by
  refine congrArg E.Pr ?_
  simp only [System.game, Quantum.Code.run, bind_map_left, each, Scheme.gaps, true_and, id_map', bind_assoc, pure_bind, serve_pure]
  exact (LawfulMonad.bind_assoc S.keygen (fun k => pure (Fin.cons k Fin.elim0 : Fin 1 → _)) fun k => S.fails true (k 0).1 ((k 0).2, (k 0).2) x a).symm
theorem small {Q : Type} {R : Q → Type} {S : Scheme Q R} {E T μ dg} {ε : ℝ} {v p : ℕ} (a : AnyKey S.toVerifier E T μ (hashedErr v dg))
    (s : Served S E fun e n => e.work (n * p + 1) * ε) (hv : v = 213632) (hp : p = v + 2 * 2 ^ 32) (h0 : 0 ≤ ε) (h : ε ≤ 1 / 2 ^ 1300) : Small S E := by
  subst hp hv
  have w (n : ℕ) (k : ℕ) (hn : n ≤ 2 ^ (2 * k)) : (Effort.quantum (2 ^ 32) (2 ^ 32) 0).work n ≤ (2 ^ k + 2 ^ 33) ^ 2 := by
    have a : √((0 + n : ℕ) : ℝ) ≤ 2 ^ k := Real.sqrt_le_iff.2 ⟨by positivity, by rw [zero_add, ← pow_mul, mul_comm]; exact_mod_cast hn⟩
    have b : √(((2 ^ 32 : ℕ) : ℝ) * (2 ^ 32 : ℕ)) = 2 ^ 32 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    rw [Effort.work, Core.work, b]; gcongr; norm_num
  refine ⟨fun A u => (a.forks (.quantum ..) A u).trans ((figures.1 _ _ _ 2 ((w _ 10 (by norm_num)).trans (by norm_num))).trans ?_),
    fun U due A u n => (s.gaps U due A (.quantum ..) _ u n).trans ?_, fun x a => (gapAt_eq ..).le.trans
      ((s.gaps _ _ _ (.classical 0) 0 (fun _ => by trivial) fun _ => by trivial).trans ?_)⟩
  · calc _ ≤ 1.04 * (2 ^ 10 + 2 ^ 33) ^ 2 / 2 ^ 128 := by gcongr; exact w _ 10 (by norm_num)
      _ ≤ (1 / 2 ^ 61 : ℝ) := by norm_num
  · calc _ ≤ 2 ^ 100 * (1 / 2 ^ 1300 : ℝ) := mul_le_mul ((w _ 49 (by norm_num)).trans (by norm_num)) h h0 (by positivity)
      _ = _ := by rw [show 1300 = 100 + 1200 from rfl, pow_add]; field_simp
  · simp only [Effort.work, zero_mul, zero_add, Nat.cast_zero, Nat.cast_one, one_mul]
    exact h.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num)))
theorem stuck_le (z : Sizes) (a : z.counters = 2 ^ 32) (b : z.num = 2 ^ 48 / 9) (c : z.den = 2 ^ 64) : stuck (Crt.even 9 112) z ≤ 1 / 2 ^ 1300 :=
  figures.2 _ z 112 (by decide) (by decide) ((@Nat.card_eq_fintype_card _ (_)).symm.trans (Crt.exact_sets (9, 112) (by decide)).2.2.1) a b c
theorem stuck_nonneg (G z) : 0 ≤ stuck G z := pow_nonneg (invalid_nonneg (X := leanSpace G Unit Unit Empty Unit 0 0 z) _) _
theorem nv_eq (z co sa) : let L := form In (Crt.even 9 112) 136 z co sa; nv L.S L.R = 213632 := by
  intro L
  have e : card L.S.E = 312 := Nat.card_eq_fintype_card.symm.trans Crt.card_products
  have w : ∑ i, 2 ^ (L.S.n i + 1) = 53248 := (by decide : ∑ i : Fin 9, 2 ^ (Crt.depth 9 112 i - 1 + 1) = 53248)
  rw [nv, w, e, show L.R.more = 0 from rfl]
theorem np_eq {S : Shape} (R : Rel S.K S.Wit S.Pad) {z : Sizes} (h : z.counters = 2 ^ 32) : np S R z = nv S R + 2 * 2 ^ 32 := by rw [np, h]
theorem shaped (z co sa) : ∃ y ∈ Count.sets, (form In (Crt.even 9 112) 136 z co sa).Shaped y :=
  ⟨(9, 112, 17), by decide +kernel, rfl, Real.card_bits _, (by decide : ∀ i : Fin 9, Crt.depth 9 112 i - 1 + 1 = 112 / 9 + if i.val < 112 % 9 then 1 else 0)⟩
theorem runs : Runs := by
  obtain ⟨i, j, a, b, c, ⟨e⟩⟩ := Quantum.Witness.meetsRuns
  refine ⟨i, j, a, b, c, e, small (((anyKey In _ 136 112 long _ _ (Real.page (by decide) _ rfl rfl ?_) (grinds _ _ (by norm_num) rfl rfl)
    (shaped ..)).2 e).1) ((correct In _ 136 long _ _ a).2 e).1 (nv_eq ..) (np_eq _ rfl)
    (stuck_nonneg ..) (stuck_le _ rfl rfl rfl)⟩
  exact (Real.card_bits 256).ge.trans (card_le_of_injective (fun x : In => (((⟨0, x, 0, 0, 0, ()⟩, (⟨0, 0, 0, 0, 0, ()⟩, ()), 0, ()), none,
    fun _ => none, none) : Record)) fun _ _ e => congrArg (·.1.1.x) e)
theorem digests : Digests := by
  obtain ⟨a, b, c, d, -⟩ := Quantum.Witness.meets
  let L := form In (Crt.even 9 112) 136 sizes (.keyed () 0) .hashed
  have s := (correct In _ 136 sizes (.keyed () 0) .hashed a).1.1.1
  have p : np L.S L.R sizes = nv L.S L.R + 2 * 2 ^ 32 := np_eq _ rfl
  exact ⟨a, b, c, d, small (v := nv L.S L.R) (p := np L.S L.R sizes) (((anyKey In _ 136 112 sizes (.keyed () 0) .hashed (Real.page (by decide) _ rfl rfl (Real.card_bits 256).ge)
    (grinds _ _ (by norm_num) rfl rfl) (shaped ..)).1
      (.inr Real.room)).1) s (nv_eq ..) p
    (stuck_nonneg ..) (stuck_le _ rfl rfl rfl)⟩

/-- A verifier that refuses all proofs, or a prover that gives none, is not served: the bound is at least 1 with no call and no request. -/
def Broken : Prop := ∀ (Q : Type) (R : Q → Type) (S : Scheme Q R) (E : Env Q R) b, Nonempty S.In → Nonempty S.Aux →
  (∀ pk x π, S.verify pk x π = pure none) ∨ (∀ pk k x a, Leaves (·.1.1 = none) (S.prove pk k x a)) → Served S E b → 1 ≤ b (.classical 0) 0
theorem broken : Broken := fun Q R S E b ⟨x⟩ ⟨a⟩ h s => by
  refine le_trans (le_of_eq (.trans (Nizk.pr_one _ ?_).symm (gapAt_eq S E x a))) (s.gaps _ _ _ (.classical 0) 0 (fun _ => trivial) fun _ => trivial)
  refine Hop.leaves_bind (Hop.leaves_true _) fun k _ => Hop.leaves_bind (Hop.leaves_true _) fun y _ => ?_
  rcases h with h | h
  · refine Hop.leaves_bind (Hop.leaves_true _) fun r _ => ?_
    cases r.1.1 with
    | none => exact rfl
    | some π => rw [Option.elim_some, h]; exact .inl rfl
  · exact Hop.leaves_bind (h ..) fun r e => by rw [e]; exact rfl
end Vrf.Symmetric.Ruled.Witness
