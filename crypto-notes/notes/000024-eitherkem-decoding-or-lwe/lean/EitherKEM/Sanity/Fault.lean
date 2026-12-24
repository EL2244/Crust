import EitherKEM.Combiner
import EitherKEM.Statements.Sanity
/-!
# Second ciphertexts decide the game

A scheme that ignores one bit of its ciphertexts falls to one decapsulation query. The two components of EitherKEM have
the form for which Lemma 10.2 excludes this.
-/
noncomputable section
namespace EitherKEM.Sanity
open Classical Function Sum ShannonKEM.KEM
open ShannonKEM (Bits)
set_option exponentiation.threshold 400
variable {P : Params} {SecretKey Coins PK CT V : Type} {h d : ℕ}

/-- Set bit `p` of the challenge, have the result decapsulated, and compare bit `i` of the two keys. -/
def flipper (p : CT) (i : Fin P.keyLength) (h d : ℕ) :
    ClassicalProgram (queries P CT V h d).toInterface (Input P PK Empty CT 1) Unit where
  Wire := V ⊕ Fin P.keyLength
  steps := [.gate (fun _ _ => 1) (inr (inr i)) (inr (inr i)) (inl (inr (inr (0, inl p)))),
    .ask .decaps (fun q => inl (inr (inr (0, inl q)))) .inr,
    .gate (fun a b => if a = b then 1 else 0) (inr (inr i)) (inl (inr (inr (0, inr i)))) (inr (inr i))]
  output _ := inr (inr i)

theorem flipper_accepts (p : CT) (i : Fin P.keyLength) (O : (queries P CT V h d).Oracles)
    (y : Bits (Input P PK Empty CT 1)) : (flipper p i h d).accepts O y =
      if O .decaps (update (fun q => y (inr (inr (0, inl q)))) p 1) (inr i) = y (inr (inr (0, inr i))) then 1 else 0 := by
  have asked : (update (y ⧺ (0 : Bits (V ⊕ Fin P.keyLength))) (inl (inr (inr (0, inl p)))) 1 ∘
      fun q => inl (inr (inr (0, inl q)))) = update (fun q => y (inr (inr (0, inl q)))) p 1 := by
    funext q
    by_cases same : q = p
    · rw [same, comp_apply, update_self, update_self]
    · rw [comp_apply, update_of_ne (by simpa), update_of_ne same, elim_inl]
  simp only [ClassicalProgram.accepts, ClassicalProgram.run, flipper, List.foldl, run_gate, comp_apply, update_self]
  simp only [Step.run, State.start, asked]
  rw [write_elsewhere _ _ (v := inl _) (by simp), show (inr (inr i) : _ ⊕ _) = Embedding.inr (inr i) from rfl, write_at]
  simp

variable [Finite SecretKey] [Nonempty SecretKey] [Finite Coins] [Nonempty Coins]

/-- She always accepts the real key, unless the exchange fails, and a random key half of the time. -/
theorem flipper_wins (K : KEM P SecretKey Coins PK CT V) (p : CT) (i : Fin P.keyLength) {δ : ℝ}
    (zero : ∀ H pk x, (K.encaps H pk x).1 p = 0) (ignores : ∀ H σ ct, K.decaps H σ (update ct p 1) = K.decaps H σ ct)
    (rare : ∀ σ x, (unif P.Hash).pr (¬ K.Agrees · σ x) ≤ δ) :
    1 / 2 - δ ≤ K.advantage (fun _ _ _ => 0) (flipper p i h d).accepts := by
  have answer (H σ pk) (x : Fin 1 → Coins) :
      K.oracles (h := h) (d := d) H σ (fun c => (K.encaps H pk (x c)).1) .decaps
        (update (K.encaps H pk (x 0)).1 p 1) (inr i) = (K.decaps H σ (K.encaps H pk (x 0)).1).2 i := by
    have new : ¬ ∃ c, (K.encaps H pk (x c)).1 = update (K.encaps H pk (x 0)).1 p 1 := fun ⟨c, same⟩ =>
      zero_ne_one ((zero H pk (x c)).symm.trans ((congrFun same p).trans (update_self ..)))
    simp only [KEM.oracles, ite_eq_right new, ignores, elim_inr]
  have real : 1 - δ ≤ K.game (fun _ _ _ => 0) (flipper p i h d).accepts true := by
    calc 1 - δ ≤ (unif SecretKey).ex fun σ => (unif (Fin 1 → Coins)).ex fun x =>
            (unif P.Hash).ex fun H => if K.Agrees H σ (x 0) then 1 else 0 :=
          Law.const_le_ex _ fun σ => Law.const_le_ex _ fun x => by
            have := rare σ (x 0)
            rw [Law.pr_not, Law.pr_eq] at this
            linarith
      _ = (unif P.Hash).ex fun H => (unif SecretKey).ex fun σ => (unif (Fin 1 → Coins)).ex fun x =>
            if K.Agrees H σ (x 0) then 1 else 0 :=
          (Law.ex_congr _ fun _ => Law.ex_comm ..).trans (Law.ex_comm ..)
      _ ≤ _ := Law.ex_mono _ fun H => Law.ex_mono _ fun σ => by
          rcases found : K.keyPair H σ with _ | pk
          · simp [KEM.Agrees, found]
          refine Law.ex_mono _ fun x => Law.const_le_ex _ fun random => ?_
          refine le_trans ?_ (flipper_accepts ..).ge
          by_cases agrees : K.Agrees H σ (x 0)
          · obtain ⟨pk', found', right⟩ := id agrees
            cases found.symm.trans found'
            exact ((ite_eq_left agrees).trans (ite_eq_left ((answer H σ pk x).trans (by rw [right]; rfl))).symm).le
          · exact (ite_eq_right agrees).trans_le (ite_nonneg zero_le_one le_rfl)
  have random : K.game (fun _ _ _ => 0) (flipper p i h d).accepts false ≤ 1 / 2 := by
    refine Law.ex_le_const _ fun H => Law.ex_le_const _ fun σ => ?_
    rcases K.keyPair H σ with _ | pk
    · exact one_half_pos.le
    refine Law.ex_le_const _ fun x => le_of_eq ?_
    let b := (K.decaps H σ (K.encaps H pk (x 0)).1).2 i
    calc _ = (unif (Fin 1 → Key P)).pr (fun random => random 0 i = b) := by
          rw [Law.pr_eq]
          refine Law.ex_congr _ fun random => (flipper_accepts ..).trans (if_congr ?_ rfl rfl)
          exact (Eq.congr_left (answer H σ pk x)).trans eq_comm
      _ = (unif (Key P)).pr (· i = b) := pr_unif_comp (law_apply (K := fun _ => Key P) 0) (· i = b)
      _ = (unif ShannonKEM.Bit).pr (· = b) := pr_unif_comp (law_apply (K := fun _ => ShannonKEM.Bit) i) (· = b)
      _ = _ := by simp [pr_unif_eq]
  exact le_trans (by linarith) (le_abs_self _)

theorem ignored_bit_is_fatal : IgnoredBitIsFatal := by
  intro L listed X CT
  have : L.Listed := ⟨listed⟩
  have sizes := L.sizes
  have dropped {_ : DecidableEq CT} (ct : Bits CT) :
      update ct (inl (inr ())) 1 ∘ Sum.map inl id = ct ∘ Sum.map inl id :=
    funext fun q => update_of_ne (by cases q <;> nofun) ..
  have reads (H σ) (ct : Bits CT) : X.faulty.decaps H σ ct = X.eitherKEM.decaps H σ (ct ∘ Sum.map inl id) := rfl
  have writes (H pk x) : (X.faulty.encaps H pk x).1 ∘ Sum.map inl id = (X.eitherKEM.encaps H pk x).1 :=
    funext fun | inl _ | inr _ => rfl
  have key (H pk x) : (X.faulty.encaps H pk x).2 = (X.eitherKEM.encaps H pk x).2 :=
    congrArg (X.combine H pk · _ _) (writes H pk x)
  refine ⟨flipper (inl (inr ())) ⟨0, show 0 < L.κ by omega⟩ _ _, show 1 + (L.d + (1 + 0)) ≤ _ by omega,
    le_trans ?_ (flipper_wins (δ := L.δ₁ + L.δ₂) X.faulty _ _ (fun _ _ _ => rfl)
      (fun H σ ct => by rw [reads, reads, dropped]) fun σ x => le_trans (Law.pr_mono _ fun H => mt ?_)
        (rarely_fails L listed X σ x))⟩
  · have small {e : ℝ} (large : 8 ≤ e) : (1 : ℝ) / 2 ^ e ≤ 1 / 256 :=
      one_div_le_one_div_of_le (by norm_num) ((Real.rpow_le_rpow_of_exponent_le one_le_two large).trans' (by norm_num))
    rcases L.cases with rfl | rfl | rfl
    · linarith [small (e := 202.3) (by norm_num), show level1.δ₁ ≤ 1 / 256 by norm_num [level1],
        show level1.δ₂ = 1 / 2 ^ (202.3 : ℝ) from rfl]
    · linarith [small (e := 356.3) (by norm_num), show level3.δ₁ ≤ 1 / 256 by norm_num [level3],
        show level3.δ₂ = 1 / 2 ^ (356.3 : ℝ) from rfl]
    · linarith [small (e := 282.5) (by norm_num), show level5.δ₁ ≤ 1 / 256 by norm_num [level5],
        show level5.δ₂ = 1 / 2 ^ (282.5 : ℝ) from rfl]
  · exact fun ⟨pk, found, right⟩ => ⟨pk, found, by rw [reads, writes, key, right]⟩

open Combiner in
/-- Lemma 10.2 applies to both components. -/
theorem components_have_heads {L : Level} (listed : L ∈ levels) (X : L.Implementation) :
    Nonempty (Heads X.shannonKEM Shannon.domains) ∧ Nonempty (Heads X.lweKEM LWE.domains) :=
  have : L.Listed := ⟨listed⟩
  ⟨⟨Shannon.heads X⟩, ⟨LWE.heads X⟩⟩

end EitherKEM.Sanity
