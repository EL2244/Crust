import KRW.Certificates.TwoProofs
import KRW.Certificates.Completeness
import KRW.Certificates.RandomizedMaps

/-! # Proofs of "`A` or `B`" that do not reveal which -/

noncomputable section

namespace KRW

open Complexity

variable {α σ : Type} [Bits α] [Bits σ]

/-- A system of proofs for "`A a` or `B s`", made and checked in depth `c`. Formulas of cost `d` tell the proofs that come from
`B s` from those that come from `A a` with advantage at most `η`. -/
structure EitherProof (M : Measure) (A : α → Prop) (B : σ → Prop) (c d η : ℝ) where
  length : ℕ
  short : lg length ≤ c
  Accepts : α → σ × (Fin length → Bool) → Prop
  cheap : ∀ a, M.Decides c (Accepts a)
  sound : ∀ a x, Accepts a x → A a ∨ B x.1
  /-- The prover who has a witness for `B s` built in, and is given `a`. -/
  prove : σ → RandomizedMap c α (Fin length → Bool)
  complete : ∀ s, B s → ∀ P ∈ (prove s).support, ∀ a, Accepts a (s, P.1 a)
  /-- The prover who has a witness for `A a` built in, and is given `s`. -/
  simulate : ∀ a, A a → ∃ S : RandomizedMap c σ (Fin length → Bool), ∀ s, B s → M.Indist d η ((prove s).on a) (S.on s)

theorem QuadraticSystem.len_proofs_le (Q : QuadraticSystem α) {l n : ℕ} (hQ : Q.size ≤ n) (hl : l + 1 ≤ n) :
    len (Q.Proofs l) ≤ 16 * n ^ 3 := by
  have hV : Fintype.card Q.Unknown ≤ n := (Nat.le_add_right _ _).trans hQ
  have hH : Fintype.card Q.Equation ≤ n := (Nat.le_add_left _ _).trans hQ
  have hl' : l ≤ n := by omega
  have square : n ≤ n * n := Nat.le_mul_self n
  simp only [len_prod, len_fun, len_matrix, len_F2, Fintype.card_option, Fintype.card_fin, ZMod.card, mul_one,
    show len (UT l) = len (Matrix (Fin l) (Fin l) F2) from rfl]
  calc _ ≤ n * n + (n + n) + 2 * (n * n + (n + n * (n * n + n * n))) := by gcongr
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_left n square]

/-- Any two certifiable predicates have such proofs, if inversion is hard on average. -/
theorem nonempty_eitherProof {M : Measure} {A : α → Prop} {B : σ → Prop} {k l : ℕ} {d η : ℝ} (hA : Certifiable k A)
    (hB : Certifiable k B) (hα : len α ≤ 2 ^ k) (hσ : len σ ≤ 2 ^ k) (hl : l ≤ 2 ^ k)
    (hard : M.Indist d η (law fun τ : Triple l => (τ, invert τ)) (law fun τ : Triple l => (τ, invert τ + 1))) :
    Nonempty (EitherProof M A B (11 * k + 65) (d - (11 * k + 65)) η) := by
  have k0 : (0 : ℝ) ≤ k := k.cast_nonneg
  obtain ⟨P, sizeP, hP⟩ := hA.exists_system hα
  obtain ⟨Q, sizeQ, hQ⟩ := hB.exists_system hσ
  have double : 2 ^ (k + 3) = 8 * 2 ^ k ∧ 2 ^ (k + 4) = 16 * 2 ^ k := ⟨by ring, by ring⟩
  have size : (P.or Q).size ≤ 2 ^ (k + 4) := by rw [P.size_or Q]; omega
  have dim : l + 1 ≤ 2 ^ (k + 4) := by have := Nat.two_pow_pos k; omega
  have lgSize := lg_le_natCast_iff.2 size
  have lgDim := lg_le_natCast_iff.2 dim
  have prover (z r) : Measure.depth.Computes (11 * k + 65) fun y : (α × σ) × Triple l =>
      write ((P.or Q).prove y.1 (fun _ => z) y.2 r) :=
    ((QuadraticSystem.computes_prove lgSize lgDim _ r).proj_comp write (isProj_write .id)).mono (by push_cast; linarith)
  choose! w hw using fun s => (hQ s).2
  refine ⟨{
    length := len ((P.or Q).Proofs l)
    short := (lg_le_natCast_iff (k := 3 * k + 16)).2 (((P.or Q).len_proofs_le size dim).trans_eq (by ring)) |>.trans
      (by push_cast; linarith)
    Accepts := fun a x => (P.or Q).Accepts (a, x.1) (read x.2)
    cheap := fun a => ((QuadraticSystem.decides_accepts lgSize lgDim).comp_proj (fun x : σ × _ => ((a, x.1), read x.2))
      (((IsProj.const a).prodMk IsProj.id.fst).prodMk (isProj_read IsProj.id.snd))).mono (by push_cast; linarith)
    sound := fun a x h => (QuadraticSystem.sound h).elim fun _ hz => hz.cases.imp (hP a).1 (hQ x.1).1
    prove := fun s => (unif (Triple l)).bind fun τ => law fun r : (P.or Q).Coins l =>
      ⟨_, (prover (Sum.elim 0 (w s)) r).comp_proj fun a : α => ((a, s), τ)⟩
    complete := fun s hs φ mem a => ?_
    simulate := fun a ha => ?_ }⟩
  · obtain ⟨τ, -, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨r, rfl⟩ := mem_support_law.1 mem
    simp only [read_write]
    exact QuadraticSystem.complete ((hw s hs).inr a) τ r
  · obtain ⟨z, hz⟩ := (hP a).2 ha
    exact ⟨(unif (Triple l)).bind fun τ => law fun r : (P.or Q).Coins l =>
        ⟨_, (prover (Sum.elim z 0) r).comp_proj fun s : σ => ((a, s), τ)⟩,
      fun s hs => ((QuadraticSystem.witness_indist lgSize lgDim (hz.inl s) ((hw s hs).inr a) hard).map
        (.proj (isProj_write .id))).mono (by push_cast; linarith) le_rfl⟩

end KRW
