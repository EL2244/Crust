import TowerProofs.OracleRandomFunction
import TowerProofs.KeccakLeafLayout
import TowerProofs.Blake3EndStatement
/-! One plain oracle step. Only the oracle of the proofs checked is ideal; the conclusion Φ is free and may speak of real functions. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs
open TowerField Rows
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
theorem Ideal.bound0 {Qy Ent α : Type} (I : Ideal Qy Ent) {R : Finset Ent → Prop} {M Q : ℕ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (s : I.Step R M u v) (h0 : ¬ R ∅) (hM : Q ≤ M)
    (A : OP Qy Ent α) (hQ : ∀ ω, (A.calls (I.ans ω)).length ≤ Q) {E : I.Ω → Prop} (h : ∀ ω, E ω → R (I.log ω A ∅)) : I.Pr E ≤ Q * u + v * (Q ^ 2 / 2) := by
  have := I.bound hu hv s h0 (by simpa using hM) A hQ
  rw [Ideal.PrC_empty, card_empty, Nat.cast_zero, mul_zero, add_zero] at this
  exact (I.Pr_mono h).trans this
namespace BlakeCipher.NF
variable {π : Par} {n0 : ℕ} (N : NF π n0) {α : Type} (p : N.X → IOP (List K) (Cell0 n0) (List K) α) (Φ : N.X → List (Tab (List K)) → α → Prop)
/-- every proof whose verifier passes on calls shown by D has Φ on the tables that D holds under its roots -/
def Know (D : Finset (In × Cell π)) : Prop := ∀ f a, Ex (prim π (· ∈ D)) N f (p f) (N.fd f) [] 0 [] [] a → ∃ tr, N.fmt.Acc (· ∈ D) f (N.ver p f) [] tr a ∧ Φ f (N.fmt.tabs (· ∈ D) f tr) a
def Bad1 (ε : ℝ) (B : Log In (Cell π)) (e : In × Cell π) : Prop := N.fmt.Bad ε (N.ver p) Φ B e ∨ Zero π e
variable {N p Φ} {ε : ℝ}
theorem know (s : ∀ f, (p f).Safe ε (Φ f) []) {D} (lw : Law π (· ∈ D)) (n : ¬ (sig π).Rb (N.Bad1 p Φ ε) D) : N.Know p Φ D := fun f a e =>
  (e.acc (fun e m x => n (.inr ⟨e, m, .inr (.inr x)⟩)) lw).imp fun _ k => ⟨k, N.fmt.readout (fun _ _ => .inl) n (N.ver_safe (s f)) k⟩
theorem bad1_dens (e0 : 0 ≤ ε) (c0 : #π.C0 ≤ 2 ^ 40) (B x) : (#{y | N.Bad1 p Φ ε B (x, y)} : ℝ) ≤ (ε + 1 / 2 ^ 215) * Fintype.card (Cell π) := by
  have a : (#π.C0 : ℝ) ≤ 2 ^ 40 := by exact_mod_cast c0
  have z := (zero_density (π := π) x).trans (mul_le_mul_of_nonneg_right (show _ ≤ (1 / 2 ^ 215 : ℝ) by linarith) (by positivity))
  rw [add_mul]
  refine le_trans ?_ (add_le_add (N.fmt.bad_density (N.ver p) Φ e0 B x) z)
  rw [← Nat.cast_add]
  refine Nat.cast_le.mpr ((card_le_card fun y m => ?_).trans (card_union_le _ _))
  simp only [mf, mem_univ, true_and, mem_union] at m ⊢; exact m
theorem bad1_cl (B e) (h : N.Bad1 p Φ ε B e) : (srt π e.1.ct).cl ≠ none := h.elim (fun ⟨_, _, _, ⟨_, t, _⟩, _⟩ => by rw [t.abs]; nofun) zero_cl
noncomputable def b1 (ε v Q : ℝ) : ℝ := ρ ^ 2 * (Q * (ε + 1 / 2 ^ 214) + v * Q ^ 2 / 2 ^ 256)
variable (s : ∀ f, (p f).Safe ε (Φ f) []) (he : 1 / 2 ^ 168 ≤ ε) (c0 : #π.C0 ≤ 2 ^ 40) (hJ : π.J + 1 ≤ 2 ^ 40) {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 129)
include s he c0 hJ q0
/-- G a random function -/
theorem knowG (A : OP In (In × Cell π) β) (hQ : ∀ ω, (A.calls ((idealG π).ans ω)).length ≤ Q) : (idealG π).Pr (fun ω => ¬ N.Know p Φ ((idealG π).log ω A ∅)) ≤ b1 ε (3 / 2) Q := by
  have e0 : (0 : ℝ) ≤ ε := le_trans (by positivity) he
  refine ((idealG π).bound0 (by positivity) (by positivity) (stepG π hJ (by positivity) (bad1_dens e0 c0) bad1_cl) Sig.not_rb_empty (by omega) A hQ fun ω c =>
    by_contra fun n => c (know s (lawG π (Ideal.log_gr _ ω _ _ nofun)) n)).trans (le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ rho1)))
  have : (0 : ℝ) ≤ Q := by positivity
  nlinarith
/-- BLAKE3's cipher, both directions -/
theorem knowC (A : OP (In ⊕ (D × D) × Out) (In × Cell π) β) (hQ : ∀ ω, (A.calls ((ideal π hJ).ans ω)).length ≤ Q) : (ideal π hJ).Pr (fun ω => ¬ N.Know p Φ ((ideal π hJ).log ω A ∅)) ≤ b1 ε (3 / 2) Q := by
  have e0 : (0 : ℝ) ≤ ε := le_trans (by positivity) he
  have r0 := pow_nonneg (zero_le_one.trans rho1) 2
  refine ((ideal π hJ).bound0 (by positivity) (by positivity) (step π hJ (he.trans (le_add_of_nonneg_right (by positivity))) (bad1_dens e0 c0) bad1_cl) Sig.not_rb_empty (by omega) A hQ fun ω c =>
    by_contra fun n => c (know s (law π hJ (Ideal.log_gr _ ω _ _ nofun)) n)).trans ?_
  have : (0 : ℝ) ≤ ρ ^ 2 * Q := by positivity
  unfold b1; nlinarith
end BlakeCipher.NF
namespace FamilyFormats.KFm
open BlakeCipher BlakeCompression
variable {κ : FamilyFormats.Par} (N : KFm κ) {α : Type} (p : N.X → IOP St (Cell0 κ) (List K) α) (Φ : N.X → List (Tab (List K)) → α → Prop)
def Know (D : Finset (St × FamilyFormats.Cell κ)) : Prop := ∀ f a, FamilyFormats.Ex (FamilyFormats.prim κ (· ∈ D)) N f (p f) (some (N.cid f)) [] [] a → ∃ tr, N.fmt.Acc (· ∈ D) f (up (p f)) [] tr a ∧ Φ f (N.fmt.tabs (· ∈ D) f tr) a
variable {N p Φ} {ε : ℝ}
/-- Keccak-f a random permutation, both directions -/
theorem knowK (s : ∀ f, (p f).Safe ε (Φ f) []) (he : (#κ.C0 + 1) / 2 ^ 256 ≤ ε) (hK : κ.J + 1 ≤ 2 ^ 16) {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 129)
    (A : OP (St ⊕ St) (St × FamilyFormats.Cell κ) β) (hQ : ∀ ω, (A.calls ((FamilyFormats.ideal κ hK).ans ω)).length ≤ Q) : (FamilyFormats.ideal κ hK).Pr (fun ω => ¬ N.Know p Φ ((FamilyFormats.ideal κ hK).log ω A ∅)) ≤ NF.b1 ε 1 Q := by
  have e0 : (0 : ℝ) ≤ ε := le_trans (by positivity) he
  have r0 := pow_nonneg (zero_le_one.trans rho1) 2
  refine ((FamilyFormats.ideal κ hK).bound0 (by positivity) (by positivity) (FamilyFormats.step κ hK (Bad := N.fmt.Bad ε (fun f => up (p f)) Φ) he (fun B x => by convert N.fmt.bad_density _ Φ e0 B x) fun _ _ ⟨_, _, _, c, _⟩ => N.chain_w c)
    Sig.not_rb_empty (by omega) A hQ fun ω c => by_contra fun n => c fun f a e => (e.acc hK (FamilyFormats.law κ hK (Ideal.log_gr _ ω _ _ fun _ m => (notMem_empty _ m).elim))).imp fun _ k =>
      ⟨k, N.fmt.readout (ver := fun f => up (p f)) (fun _ _ => id) n (up_safe (s f)) k⟩).trans ?_
  have : (0 : ℝ) ≤ ρ ^ 2 * Q := by positivity
  unfold NF.b1; nlinarith
end FamilyFormats.KFm
/-- at 2^-132: weight 3/2 is below 1 at 3 x 2^126 calls (127.58 bits), weight 1 at 15 x 2^124 (127.9) -/
theorem b1_bits : BlakeCipher.NF.b1 (1 / 2 ^ 132) (3 / 2) (3 * 2 ^ 126) < 1 ∧ BlakeCipher.NF.b1 (1 / 2 ^ 132) 1 (15 * 2 ^ 124) < 1 ∧ BlakeCipher.NF.b1 (1 / 2 ^ 132) (3 / 2) (15 * 2 ^ 108) < 1 / 2 ^ 20 := by
  simp only [BlakeCipher.NF.b1, BlakeCipher.ρ]; norm_num
#print axioms BlakeCipher.NF.knowG
#print axioms BlakeCipher.NF.knowC
#print axioms FamilyFormats.KFm.knowK
end TowerProofs
