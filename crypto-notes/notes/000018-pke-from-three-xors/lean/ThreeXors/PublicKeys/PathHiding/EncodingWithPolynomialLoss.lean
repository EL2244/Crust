import ThreeXors.PublicKeys.PathHiding.ComponentsFromGenerator
import ThreeXors.PublicKeys.PathHiding.CorrectnessOfEncoding
import ThreeXors.PublicKeys.PathHiding.HybridsAlongPath
import ThreeXors.PublicKeys.PathHiding.ObfuscatingNodePrograms
import ThreeXors.PublicKeys.PathHiding.RenamingStatesAndCoins

/-! # Choosing the parameters

A form of Theorem 14.10 for programs whose states are strings (`exists_encoding`). An input of the obfuscated node
program has `l` bits: one for the child, about log d for the level, and the rest for the address of a gate. So the
obfuscator's circuit fits in the addresses if it is 4 (d + 1) times smaller than the truth table. This is the only place
where the construction needs the obfuscator to be compressing. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 16384

namespace Pke.Path.Pass

open Unif Garble
open Notions (Description)

section Kit
variable {α : Type} {e : α → Unif.Tree} {n u w σ o b d : α → ℕ} {Γ : α → Type} [∀ a, Coded (Γ a)] [∀ a, Fintype (Γ a)]
  {K : ∀ a, Kit (n a) (u a) (w a) (σ a) (o a) (Γ a)} {M : ∀ a, Maker (n a) (u a) (w a) (σ a) (o a) (b a) (Γ a)}

/-- A kit and an obfuscator for its node programs give a polynomial-time encoding whose coins and values are strings. It
is perfectly correct, and path hiding with a polynomial loss `X`. -/
theorem exists_encoding_of_kit (hK : Kit.Computed e K) (hM : Maker.Computed e M) (fits : ∀ a, (K a).Fits)
    (depth : ∀ a, (K a).depth = d a) :
    ∃ (r' b' : α → ℕ) (B : ∀ a, Encoding (V (σ a)) (V (o a)) (V (r' a)) (V (b' a)) (d a)),
      PTime e r' ∧ PTime e b' ∧ Encoding.Computed e B ∧ ∃ X : α → ℕ, PBound e X ∧ ∀ a, (K a).Serves (M a) →
        (∀ x ρ z, (B a).read ((B a).enc x ρ) z = (K a).toProgram.value x z) ∧
        ∀ (S S' : ℕ) (ε : ℝ), (K a).Secure S ε → (∀ Δ Δ', (K a).parts.program Δ = (K a).parts.program Δ' →
          law ((M a).obf Δ) ≈[S, ε] law ((M a).obf Δ')) → (S' + 1) * X a ≤ S →
          (B a).Hiding (K a).toProgram S' (X a * ε) := by
  obtain rfl : (fun a => (K a).depth) = d := funext depth
  have hn := hK.hn
  have hw := hK.hw
  have hb := hM.hb
  have gates := Listed.cube hK.hw hM.addresses
  have levels := Listed.cube hK.hu hK.levels
  -- Write the coins and the encodings as strings.
  obtain ⟨r', φ, hr', hφ⟩ := PSpace.exists_rename (e := e)
    (Y := fun a => (Group (u a) (w a) → Piece (n a)) × V (n a) × Kids (n a) × (V (w a) → F2)) (by ptime)
  obtain ⟨b', ψ, hb', hψ⟩ := PSpace.exists_rename (e := e)
    (Y := fun a => View (n a) (u a) (w a) (Wiring (w a)) (Piece (n a)) (V (b a))) (by ptime)
  -- The loss is polynomial in the sizes `c` and `T` of the components and the number of addresses.
  obtain ⟨c, hc, small⟩ := hK.exists_small
  obtain ⟨T, hT, small'⟩ := hK.exists_system_small hM
  have four : PBound e fun a => 4 ^ w a := (hM.addresses.mul hM.addresses).of_le fun a => (mul_pow 2 2 _).le
  have groups : PBound e fun a => 2 ^ (u a + w a) := (hK.levels.mul hM.addresses).of_le fun a => (pow_add ..).le
  have := hK.depth.pbound
  have := hM.addresses
  refine ⟨r', b', fun a => ((K a).system (M a)).encoding.recode (φ a) (ψ a), hr', hb', (hK.encoding hM).recode hφ hψ,
    fun a => 27000 * (((K a).depth + 2) * (10 * 2 ^ (u a + w a) * T a ^ 3) + 1) * 4 ^ w a * (c a + 1) ^ 3 +
      20 * ((K a).depth + 1) ^ 2 * 2 ^ w a * (T a + 1) * (100 * 4 ^ w a * (c a + 4)), by ptime,
    fun a serves => ⟨fun x ρ z => ?_, fun S S' ε secure obf le x x' z agree => ?_⟩⟩
  · simpa only [Encoding.recode, Equiv.symm_apply_apply] using! System.read_enc (Kit.exact (fits a) serves) x _ z
  -- The components are secure, and so the encoding is path hiding.
  · beta_reduce at le
    have parts := Kit.secure (s' := S' + ((K a).depth + 2) * (10 * 2 ^ (u a + w a) * T a ^ 3)) (fits a) serves secure
      (small a) obf (le_trans (by
        generalize ((K a).depth + 2) * (10 * 2 ^ (u a + w a) * T a ^ 3) = x
        calc _ ≤ 27000 * ((S' + 1) * (x + 1)) * 4 ^ w a * (c a + 1) ^ 3 := by gcongr; nlinarith
          _ = (S' + 1) * (27000 * (x + 1) * 4 ^ w a * (c a + 1) ^ 3) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right ..)) le)
    refine (((System.encoding_hiding parts (small' a serves) serves.depth_lt le_rfl).recode (φ a)
      (hψ.isRenaming a).proj) x x' z agree).mono le_rfl ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ secure.lab.nonneg
    exact_mod_cast Nat.le_add_left ..

end Kit

variable {α : Type} {e : α → Unif.Tree} {n σ o d l : α → ℕ}

/-- **Path-hiding encodings,** for an obfuscator given by its circuit `C`. It has to handle circuits with `c` gates,
which is enough for the node program. This number depends only on the tree program, the generator and `l`, so it is
known before the obfuscator is chosen. -/
theorem exists_encoding (hn : PTime e n) {step : ∀ a, V (n a) → V (n a) × F2}
    (time : PTime (ext e fun a => V (n a)) fun p => step p.1 p.2) (hσ : PTime e σ) (ho : PTime e o) (hd : PTime e d)
    (hl : PTime e l) {P : ∀ a, Program (V (σ a)) (V (o a))} (hP : Program.Computed e P) :
    ∃ c, PBound e c ∧ ∀ {α' : Type} {e' : α' → Unif.Tree} (φ : α' → α) (_ : PTree e' fun a => e (φ a))
      {s r b g : α' → ℕ} (_ : PTime e' s) (_ : PTime e' r) (_ : PTime e' b) (_ : PBound e' fun a => 2 ^ l (φ a))
      {C : ∀ a, Gates (Fin (4 * (l (φ a) + s a + s a) ^ 2 + r a)) (Fin (b a)) (g a)} (_ : UGates e' C)
      {eval : ∀ a, V (b a + l (φ a)) → V (s a)} (_ : PTime (ext e' fun a => V (b a + l (φ a))) fun p => eval p.1 p.2),
      ∃ (r' b' : α' → ℕ) (B : ∀ a, Encoding (V (σ (φ a))) (V (o (φ a))) (V (r' a)) (V (b' a)) (d (φ a))),
        PTime e' r' ∧ PTime e' b' ∧ Encoding.Computed e' B ∧ ∃ X, PBound e' X ∧ ∀ a, c (φ a) ≤ s a →
          4 * (d (φ a) + 1) * (4 * (l (φ a) + s a + s a) ^ 2 + r a + g a + b a) ≤ 2 ^ l (φ a) →
          (∀ (x : Description (l (φ a)) (s a) (s a)) ρ z,
            eval a (Fin.append ((C a).run (Fin.append x ρ)) z) = x.run z) →
          (∀ x ρ z, (B a).read ((B a).enc x ρ) z = (P (φ a)).value x z) ∧
          ∀ S S' ε, Pseudorandom S ε (step (φ a)) → (∀ x x' : Description (l (φ a)) (s a) (s a), x.run = x'.run →
            (law fun ρ => (C a).run (Fin.append x ρ)) ≈[S, ε] law fun ρ => (C a).run (Fin.append x' ρ)) →
            (S' + 1) * X a ≤ S → (B a).Hiding (P (φ a)) S' (X a * ε) := by
  -- A level takes `u` bits and a child one. The other bits of an input are the address of a gate.
  let u (a : α) : ℕ := (d a).log2 + 1
  have hu : PTime e u := hd.log2.succ
  have levels (a : α) : 2 ^ u a ≤ 2 * (d a + 1) := by
    rcases Nat.eq_zero_or_pos (d a) with zero | pos
    · simp [u, zero]
    · have := Nat.log2_self_le pos.ne'
      simp only [u, pow_succ]
      omega
  obtain ⟨Γ, _, _, K, hK, spec, T, hT, safe⟩ := exists_kit hn time hσ ho hd hu
    (((PBound.const 2).mul (hd.pbound.add (.const 1))).of_le levels) (w := fun a => l a - (u a + 1))
    (hl.subNat hu.succ) hP
  -- The node program has a description with `c₁` gates, into which its data are hardwired by a projection.
  obtain ⟨c₀, hc₀, small⟩ := hK.exists_small
  obtain ⟨c₁, hc₁, hardwire⟩ := exists_hardwiring
    (f := fun a Δ z => (K a).parts.program Δ (ofAddress (u a) (l a - (u a + 1)) z)) hK.pSpace_data hK.pSpace_value
    hl (by ptime [hK.program, ptime_ofAddress hK.hu hK.hw])
  refine ⟨fun a => c₀ a + c₁ a + 1, (hc₀.add hc₁).add (.const 1),
    fun φ hφ s r b g hs hr hb few C hC eval heval => ?_⟩
  -- Now the obfuscator is given. Apply it to these descriptions, and take the resulting encoding.
  obtain ⟨code, pad, cut, hcode, hcut, wired⟩ := hardwire φ hφ hs
  have hK' := hK.pull _ hφ
  have hl' := hl.pull _ hφ
  obtain ⟨M, hM, maker⟩ := exists_maker hK' (few.two_pow_of_le fun _ => Nat.sub_le ..) hl' (by ptime) hr hb hcode hC
    (eval := fun a x => cut a (eval a x)) (hcut.substAlong (f := cut) _ ptree_ext heval)
  obtain ⟨r', b', B, hr', hb', hB, X, hX, good⟩ := exists_encoding_of_kit hK' hM (fun a => (spec _).2.2.1)
    fun a => (spec _).2.1
  have hT' := hT.pull _ hφ
  refine ⟨r', b', B, hr', hb', hB, fun a => (X a + 1) * (T (φ a) + 1), by ptime, fun a large room correct => ?_⟩
  beta_reduce at large
  -- The obfuscator is compressing, so its circuit fits in the addresses.
  have square : s a ≤ (l (φ a) + s a + s a) ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero _)
  generalize hm : 4 * (l (φ a) + s a + s a) ^ 2 + r a + g a + b a = m at room
  have key : m * 2 ^ (u (φ a) + 1) ≤ 2 ^ l (φ a) :=
    le_trans (by rw [pow_succ]; nlinarith [Nat.mul_le_mul_left m (levels (φ a))]) room
  have le : u (φ a) + 1 ≤ l (φ a) :=
    (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ (by omega)).trans key)
  rw [← Nat.sub_add_cancel le, pow_add 2 (l (φ a) - _)] at key
  replace key := Nat.le_of_mul_le_mul_right key (by positivity)
  -- Hence it suits the node program, and the encoding is correct.
  obtain ⟨inv, run⟩ := wired a (by omega) (by omega)
  obtain ⟨obf, read, net⟩ := maker a
  have serves : (K (φ a)).Serves (M a) :=
    ⟨(spec _).2.1 ▸ Nat.lt_log2_self, fun Δ ρ => funext fun x => by
      rw [obf, read, correct, run, inv, ofAddress_address (by omega)],
      net (hm ▸ key) ((spec _).2.2.2 (by have := (small (φ a)).short; omega))⟩
  rw [← (spec _).1]
  refine ⟨(good a serves).1, fun S S' ε step indist size x x' z agree => ?_⟩
  beta_reduce at size
  have pos := step.nonneg
  -- For path hiding, the generators are secure because `step` is, and node programs with the same truth table have
  -- descriptions of the same function.
  have size' : (S' + 1) * X a + T (φ a) ≤ S :=
    le_trans (Nat.le.intro (k := S' * T (φ a) + (S' + 1) * X a * T (φ a) + S' + 1) (by ring)) size
  have coins : (law fun (ρ : V (l (φ a) - (u (φ a) + 1)) → F2) (i : Fin (r a)) => ρ (bin _ i)) = unif _ :=
    law_restrict fun i j eq => Fin.ext (bin_injOn (by have := i.2; omega) (by have := j.2; omega) eq)
  refine ((good a serves).2 _ S' ((T (φ a) + 1) * ε) ?_ (fun Δ Δ' same => ?_) le_rfl x x' z agree).mono le_rfl ?_
  · exact safe _ _ _ _ (step.mono size' le_rfl) (by gcongr; exact le_add_of_nonneg_right zero_le_one)
  · rw [funext (obf Δ), funext (obf Δ'), law_comp coins fun ρ => (_ : Gates ..).run (Fin.append _ ρ),
      law_comp coins fun ρ => (_ : Gates ..).run (Fin.append _ ρ)]
    exact (indist _ _ (funext fun z => by rw [run, run, same])).mono (by omega)
      (le_mul_of_one_le_left pos (le_add_of_nonneg_left (T _).cast_nonneg))
  · push_cast
    nlinarith [(T (φ a)).cast_nonneg (α := ℝ)]

end Pke.Path.Pass
