import WhiteBox.Protocols
import WhiteBox.Statements.Sanity

/-! # In the non-uniform setting, our definitions are the shared library's -/

noncomputable section
namespace WhiteBox
open Complexity Cryptography Filter Generator

section
variable {X Y : ℕ → Type} [∀ t, Coded (X t)] [∀ t, Bits (X t)] [∀ t, Coded (Y t)] [∀ t, Bits (Y t)]

theorem nonuniform_indistinguishable_iff {μ ν : ∀ t, Law (X t)} :
    Setting.nonuniform.Indistinguishable μ ν ↔ Indistinguishable μ ν := by
  constructor
  · refine fun h => indistinguishable_iff_negligible.2 fun D ⟨_, ⟨c, small⟩, circuit⟩ => ?_
    simpa only [negligible_def, advantage, abs_abs, Law.bind_pure_comp, Law.pr_map] using h (fun t x => .pure (D t x))
      ⟨c, fun t => ⟨0, Nat.zero_le _, fun x => D t x.1, ((circuit t).mono (small t)).comp_proj IsProj.id.fst,
        fun _ => (law_const _).symm⟩⟩
  · rintro h D ⟨c, circuit⟩
    have outputs : Indistinguishable (fun t => (μ t).bind (D t)) fun t => (ν t).bind (D t) :=
      h.reduce ⟨c, fun _ => le_rfl⟩ (.const 1) (.of_forall fun t _ _ h => by simpa using h.bind_random (circuit t) le_rfl)
    simpa only [negligible_def, advantage, abs_abs] using
      indistinguishable_iff_negligible.1 outputs (fun _ b => b) (.of_isProj fun _ => IsProj.id)

theorem nonuniform_unpredictable {μ : ∀ t, Law (X t × Y t)} {ε : ℕ → ℝ} (h : WithAdvantage ε fun t => Unpredictable (μ t)) :
    Setting.nonuniform.Unpredictable μ ε := by
  rintro A ⟨c, circuit⟩
  obtain ⟨d, below⟩ := Shared.polyBounded_iff_eventually.1 (⟨c, fun _ => le_rfl⟩ : Shared.PolyBounded fun t => t ^ c + c)
  filter_upwards [h d, below] with t hard below
  obtain ⟨r, -, g, small, same⟩ := circuit t
  rw [funext same]
  exact ((μ t).ex_comm (unif (Str r)) _).trans_le
    (Law.ex_le_const _ fun ρ => hard (fun x => g (x, ρ)) ((small.mono below).comp_proj (by fun_prop)))

end

variable {a b m : ℕ → ℕ}

theorem IsKeyAgreement.keyAgreementIn {P : ∀ t, Protocol (Str (a t)) (Str (b t)) (Str (m t)) F2}
    (h : IsKeyAgreement .nonuniform P) : KeyAgreementIn (fun t => (P t).messages) Polynomially := by
  obtain ⟨⟨coins, sizes, sayA, sayB, keyA, keyB⟩, correct, secure⟩ := h
  replace sizes := sizes.ptime
  obtain ⟨bound, hbound, le⟩ := (PSpace.cube (n := m) sizes.snd.snd.fst).bounded
  obtain ⟨c, short⟩ := polyBounded_of_pbound hbound
  exact ⟨a, b, m, P,
    ⟨samplable_iff.2 ((PSample.unif (.cube sizes.fst)).congr fun t => (coins t).1),
      samplable_iff.2 ((PSample.unif (.cube sizes.snd.fst)).congr fun t => (coins t).2), sizes.snd.snd.snd.polyTime,
      ⟨c, fun t z => (codeLength_eq z).trans_le ((le t z).trans (short t))⟩, sayA, sayB, keyA, keyB⟩,
    fun _ => le_rfl, correct.polynomially.and (nonuniform_indistinguishable_iff.1 secure)⟩

theorem IsEncryption.encryptionExists {E : ∀ t, Encryption (Str (a t)) (Str (b t)) F2 (Str (m t))}
    (h : IsEncryption .nonuniform E) : EncryptionExists Polynomially := by
  obtain ⟨ε, small, correct⟩ := h.correct
  have gen : PPT fun t (_ : Unit) => (E t).gen := h.gen
  refine ⟨a, b, m, E, ⟨samplable_iff.2 (PPT.call gen (x := fun _ => ()) PTime.self (.const ())), h.enc, h.dec⟩,
    (small.polynomially.and (nonuniform_indistinguishable_iff.1 h.secure)).imp
      (.of_forall fun t S δ ⟨le, hidden⟩ => ⟨(correct t).mono le, fun μ μ' => ?_⟩)⟩
  have same {ν : Law (Str (a t) × Str (m t))} : ν ≈[S, δ] ν := fun D hD => by simpa using (abs_nonneg _).trans (hidden D hD)
  rcases F2.eq_zero_or_one μ with rfl | rfl <;> rcases F2.eq_zero_or_one μ' with rfl | rfl
  exacts [same, hidden, hidden.symm, same]

theorem main_theorem_for_circuits : MainTheoremForCircuits := by
  intro p G d efficient correct pseudorandom unbreakable
  have secure : IsSecure .nonuniform G :=
    ⟨correct, nonuniform_indistinguishable_iff.2 pseudorandom, d, nonuniform_unpredictable unbreakable⟩
  obtain ⟨_, _, _, P, agrees, count, -⟩ := key_agreement_from_generator _ p G efficient secure
  refine ⟨funext count ▸ agrees.keyAgreementIn, fun compiler => ?_⟩
  obtain ⟨_, _, _, E, encrypts, -⟩ := encryption_from_compiler _ p G efficient secure compiler
  exact encrypts.encryptionExists

end WhiteBox
