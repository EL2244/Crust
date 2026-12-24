import NoisyXor.Circular.OneHardBit
import NoisyXor.Circular.Stretching

/-! # Long labels

In the hint problem a label is as long as the string of all hidden bits. So we run both strings of every bit through a
generator, as Three XORs does. The label remains a known function of the hidden bits, and the other string still looks
uniform. Each hidden bit gets a public index of its own, which makes the strings independent. -/

noncomputable section
namespace NoisyXor.Circular
open Complexity Cryptography
open LpnObfuscation (planted HasCircularSecurity)

variable {G : GateSet} {T L E : ℕ}

section
variable {R V W P Q : Type}

def lengthen (f : W × P → Q) (φ : R × (V → F2) → V → P) (q : ((V → W) × R) × (V → F2)) (v : V) : Q :=
  f (q.1.1 v, φ (q.1.2, q.2) v)

variable [Bits R] [Fintype V] [Bits W] [Bits P] [Bits Q] {f : W × P → Q} {φ : R × (V → F2) → V → P}

theorem hasCirc_lengthen {s : ℕ} (hf : HasCirc f T) (hφ : HasCirc φ s) : HasCirc (lengthen f φ) (s + Fintype.card V * T) :=
  HasCirc.share (f := fun q : ((V → W) × R) × (V → F2) => φ (q.1.2, q.2)) (g := fun w v => f (w.1.1.1 v, w.2 v))
    (hφ.comp_proj (by fun_prop)) (.pi_const fun v => hf.comp_proj (by fun_prop))

theorem HidesBit.lengthen [Finite P] [Nonempty P] [Finite Q] [Nonempty Q] {v₀ : V} {index : Law W} {s : ℕ} {ε : ℝ}
    (h : HidesBit G φ v₀ E) (hf : HasCirc f T) (uniform : LooksUniformGiven G s ε index fun w => law fun seed => f (w, seed))
    (size : 2 ^ L + Fintype.card V * (2 * T) ≤ s) (level : s ≤ 2 ^ E)
    (advantage : 1 / 2 ^ E + 2 * (Fintype.card V * ε) ≤ 1 / 2 ^ L) : HidesBit G (lengthen f φ) v₀ L := by
  obtain ⟨draw, bit, alike⟩ := h
  let draw' (b : F2) := (draw b).bind fun p => (index.iid V).map fun ω => ((ω, p.1), p.2)
  -- An old instance, with both strings of every bit lengthened.
  let both (b : F2) := (index.iid V).bind fun ω =>
    (instances φ (draw b)).map fun w => ((ω, w.1), fun v b => f (ω v, w.2 v b))
  have middle : both 0 ≈[G; 2 ^ L, 1 / 2 ^ E] both 1 := IndistWith.bind _ fun ω =>
    alike.map (HasCirc.prodMk (s := 0) (IsProj.hasCirc (by fun_prop))
      (.pi_const fun v => .pi_const fun b => hf.comp_proj (by fun_prop))) (by simpa using size.trans level)
  -- It looks like a new instance, since the strings that are not selected come from uniform seeds.
  have outer (b : F2) : both b ≈[G; 2 ^ L, Fintype.card V * ε] instances (Circular.lengthen f φ) (draw' b) := by
    let fill (others : Law (V → W × Q)) := (draw b).bind fun p => others.map fun g =>
      ((fun v => (g v).1, p.1), fun v b => if b = p.2 v then f ((g v).1, φ p v) else (g v).2)
    have real : both b = fill ((joint index fun w => law fun seed => f (w, seed)).iid V) := by
      simp only [fill, joint_iid, Law.bind_map]
      rw [Law.bind_comm]
      refine Law.bind_congr _ fun ω => ?_
      rw [← law_pi_eq_pi fun v seed => f (ω v, seed)]
      simp only [instances, planted, Law.bind_map, law_map]
      refine Law.bind_congr _ fun p => law_congr fun other => ?_
      exact congrArg (Prod.mk (ω, p.1)) (funext₂ fun v b => apply_ite (fun seed => f (ω v, seed)) ..)
    have ideal : instances (Circular.lengthen f φ) (draw' b) = fill ((joint index fun _ => unif Q).iid V) := by
      rw [joint_iid, ← unif_pi]
      rfl
    rw [real, ideal]
    refine IndistWith.bind _ fun p => (IndistWith.iid uniform V).map (HasCirc.prodMk (s := 0) (IsProj.hasCirc (by fun_prop))
      (.pi_const fun v => .pi_const (s := T) fun b => ?_)) (by simpa using size)
    split_ifs
    exacts [hf.comp_proj (by fun_prop), IsProj.hasCirc (by fun_prop)]
  refine ⟨draw', fun b q hq => ?_, (((outer 0).symm.trans middle).trans (outer 1)).mono le_rfl (by linarith)⟩
  obtain ⟨p, hp, hq⟩ := Law.mem_support_bind.1 hq
  obtain ⟨ω, -, rfl⟩ := Law.mem_support_map.1 hq
  exact bit b p hp

end

/-- A hidden bit with short labels, and a generator on seeds of that length, give circular security. -/
theorem HasHiddenBit.circularSecurity {S : Type} [Fintype S] {y : ℕ} (hidden : HasHiddenBit G S T (L + 3 * y + 2))
    (generator : HasGenerator G S (Option S) T (2 ^ (L + 3 * y + 2)) (1 / 2 ^ (L + 3 * y + 2))) (small : 2 * T ≤ 2 ^ y) :
    HasCircularSecurity G (2 ^ y) ((2 ^ y) ^ 3) L := by
  obtain ⟨R, V, _, _, φ, v₀, hV, hR, hφ, hides⟩ := hidden
  have total : 2 ^ (L + 3 * y + 2) = 4 * (2 ^ y) ^ 3 * 2 ^ L := by ring
  have pos := Nat.two_pow_pos y
  generalize 2 ^ y = N at small total pos ⊢
  have calls : Fintype.card V * (2 * (N * T)) ≤ N ^ 3 :=
    calc _ = Fintype.card V * N * (2 * T) := by ring
      _ ≤ N * N * N := by gcongr; omega
      _ = _ := by ring
  have one : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v₀⟩
  have level : 2 ^ L + N ^ 3 + N * T ≤ 2 ^ (L + 3 * y + 2) := by
    have := Nat.le_mul_of_pos_left (2 * (N * T)) one
    have := Nat.le_mul_of_pos_left (2 ^ L) (pow_pos pos 3)
    have := Nat.le_mul_of_pos_right (N ^ 3) (Nat.two_pow_pos L)
    rw [total, mul_assoc]
    omega
  obtain ⟨W, _, index, f, hW, hf, uniform⟩ := (generator.mono le_rfl level).stretch pos
  refine (hides.lengthen hf uniform (by omega) (by omega) ?advantage).circularSecurity (by omega)
    (hasCirc_lengthen hf hφ) ?size
  case advantage =>
    have hybrids : (1 + Fintype.card V * (2 * N)) * 2 ^ L ≤ 1 * 2 ^ (L + 3 * y + 2) := by
      have : Fintype.card V * (2 * N) ≤ Fintype.card V * (2 * (N * T)) := by
        gcongr
        exact Nat.le_mul_of_pos_right N (one.trans hV)
      have := pow_pos pos 3
      rw [one_mul, total]
      exact Nat.mul_le_mul_right _ (by omega)
    calc _ = ((1 + Fintype.card V * (2 * N)) / 2 ^ (L + 3 * y + 2) : ℝ) := by field_simp
      _ ≤ _ := (div_le_div_iff₀ (by positivity) (by positivity)).2 (by exact_mod_cast hybrids)
  case size =>
    rw [len_prod, len_fun]
    have : T ≤ T * (N * T) := Nat.le_mul_of_pos_right T (Nat.mul_pos pos (one.trans hV))
    calc _ ≤ T * (N * T) + T * (N * T) + (T * (N * T) + T * (N * T)) := by gcongr; omega
      _ = 2 * T * (2 * T) * N := by ring
      _ ≤ N * N * N := by gcongr
      _ = _ := by ring

end NoisyXor.Circular
