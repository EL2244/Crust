import LpnToLwe.Garbling.OneInstance
import LpnToLwe.LPN.Hardness
import LpnToLwe.Reduction.Counts
import LpnToLwe.Reduction.Decryption
import LpnToLwe.Reduction.System

/-!
# The reduction

Proposition 10.2, the step that all three theorems share. A parity reader, a pad distribution and a shared instance that
fits the gates of the reader together give a pseudorandom system with a uniform matrix. We build the circuit that
decrypts the keys of the pads, garble it, and take the record of its computation as the secret.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Finset

variable {Q : ℕ} [NeZero Q] {ι B : Type} [Fintype ι] {k w d b j L K N : ℕ} {ε η : ℝ} {γ : ℕ∞}

/-- What the reduction delivers: a secret of length `L` and weight `γ`, and an error that is made of `padNoise` and of
the errors of at most `n` gates of order `j`, each garbled with the instance `I`. -/
structure ReducedSystem (S : ℕ) (ε : ℝ) (L : ℕ) (γ : ℕ∞) (padNoise : Law (ι → ZMod Q)) (I : SharedInstance Q ι)
    (n j : ℕ) where
  Col : Type
  [fintype : Fintype Col]
  /-- The secret and the error. -/
  law : Law ((Col → ZMod Q) × (ι → ZMod Q))
  /-- The sets of failing checks, one for each gate that has any. -/
  fails : Law (Multiset (Finset ℕ))
  hard : system law ≋[S, ε] unif _
  short : Fintype.card Col ≤ L
  light : ∀ p ∈ law.support, weight p.1 ≤ γ
  error : law.map Prod.snd = padNoise + fails.bind I.errors
  few : ∀ Fs ∈ fails.support, Fs.card ≤ n ∧ ∀ F ∈ Fs, #F ≤ j

attribute [instance] ReducedSystem.fintype

/-- **Proposition 10.2.** The error has the noise of one pad for each map of the reader. If the reader is balanced, the
sets of failing checks do not depend on the LPN secret. -/
theorem reduction [Fintype B] [DecidableEq B]
    -- LPN in dimension `k`:
    (lpn : HardLPN (N ^ 6) ε k N η) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 16) (hk : 100 ≤ k) (hε : (1 / 2) ^ k ≤ ε)
    -- a pad distribution with `d` symbols of `b` bits:
    {pad : Pad Q ι d b} (padSecure : pad.Secure (N ^ 6) ε) (hd : 1 ≤ d) (hb : b ≤ k)
    -- a shared instance of length `L` and weight `γ`:
    {I : SharedInstance Q ι} (secure : I.Secure j (N ^ 6) (L * ε)) (length : Fintype.card I.Col ≤ L) (hL : 1 ≤ L)
    (light : ∀ F, #F ≤ j → ∀ p ∈ I.law.support, weight (∑ i ∈ F, (p.2 i).1) ≤ γ) (hγ : 1 ≤ γ)
    -- a parity reader that the instance fits, with room for the LPN secret and for work space:
    (ρ : LinearReader (ZMod Q) B (Str w)) (fits : ρ.toReader.Fits (Fintype.card I.Share) j) (hw : w ≤ k)
    (room : k ^ 6 ≤ Fintype.card B) (hK : ρ.toReader.size ^ 2 * k ^ 6 ≤ K)
    -- and a bound `N` on all sizes.
    (hι : Fintype.card ι ≤ N) (hQ : Q ≤ N) (hN : K * d * 2 ^ b * L ≤ N) :
    ∃ R : ReducedSystem N (N * ε) (K * d * 2 ^ b * L) ((K * d : ℕ) * γ) (Fintype.card ρ.Map • pad.noise) I (K * d) j,
      Balanced ρ.gates → ∃ Fs, R.fails = Law.pure Fs := by
  -- The reader runs the decryption, and the shared instance garbles it.
  obtain ⟨t, lower, upper, f, gs, circuit, ⟨n, hn, rounds⟩, outputs⟩ := exists_decryption ρ fits hk hw hb room d
  obtain ⟨G, columns, error, sparse⟩ :=
    I.garble circuit (fun o : _ × _ × _ => outputs o.1 o.2.1 o.2.2) rounds.fits secure light
  have counts := Counts.of_rounds (inputs := Fintype.card (ρ.Map × Str w)) (Γ := ρ.toReader.size) hk lower upper hd hb
    hL Fintype.card_pos (Nat.le_add_right _ _) hn rounds.length hK hN
  have short : Fintype.card (ρ.Map × Str w ⊕ G.Col) ≤ K * d * 2 ^ b * L :=
    le_trans (by rw [Fintype.card_sum, columns]; gcongr) counts.columns
  -- Pads cover the input wires, and LPN encrypts their keys.
  let D : Setup Q ι ρ.Map (Str w) _ k d b (N ^ 6) ε _ _ :=
    ⟨fun i => linearMap (f i), _, lpn.locks (t := t) h0 h1 counts.samples (f ·.1) (·.2), pad, padSecure, G⟩
  obtain ⟨inputs, error_law⟩ := D.error_law
  refine ⟨{
    Col := ρ.Map × Str w ⊕ G.Col, law := D.secret, fails := inputs.map (failures gs), short
    hard := (D.hard le_rfl hι (short.trans hN) hQ counts.large).le <|
      counts.advantage_le ((pow_le_pow_of_le_one (by norm_num) (by norm_num) lower).trans hε)
    light := fun p hp => (D.weight_le (fun z ω hω => (sparse z ω hω).trans <|
      mul_le_mul' (Nat.cast_le.2 (rounds.active z)) le_rfl) p hp).trans (counts.weight_le hγ)
    error := error_law.trans (congrArg _ (inputs.bind_congr error))
    few := fun Fs hFs => ?_ },
    fun balanced => ⟨failures gs 0, (inputs.map_congr (rounds.balanced balanced · 0)).trans (Law.map_const _ _)⟩⟩
  obtain ⟨z, -, rfl⟩ := Law.mem_support_map.1 hFs
  exact ⟨((card_failures_le gs z).trans (rounds.active z)).trans (by have := counts.nonzero; omega),
    card_le_of_mem_failures rounds.fits z⟩

end LpnToLwe
