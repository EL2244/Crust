import BlockCiphers.ShortWitnesses.KeysWithoutSampler.UnplantedPadsLookUniform
import BlockCiphers.ShortWitnesses.Summation.FindingAllHiddenBits
import BlockCiphers.ShortWitnesses.Summation.RemovingOneSidedCoordinates
import BlockCiphers.ShortWitnesses.Summation.RepetitionsOfSolver

/-! A solver for the hint problem finds bits of the assignment planted in a matrix of keys, even if some coordinates
are one-sided (`solveH`). The keys are stretched to pseudorandom pads, the solver is run on many slices of these
pads, and the majority of its answers is taken. -/

open scoped Classical

section
noncomputable section

namespace Pke.Kdm

/-- The circuits and strings used in the sharing are small compared with n. -/
theorem sharing_small {N lam t h n : ℕ} (hN : 1 ≤ N) (hl : 2 ≤ lam) (ht : 1 ≤ t) (hh : h = lam + N + 5)
    (hn : 64 * (N + lam + t) ^ 5 ≤ n) :
    N * (N * (N * (h * (2 * h + 5)) + 2 * h + 1) + 3 * h) + N * (h + N * h) * t + ((N + 1) ^ 2 * h + h + 1) ≤ n := by
  have ⟨W, hW⟩ : ∃ W, N + lam + t = W := ⟨_, rfl⟩
  rw [hW] at hn
  have pw (i) (hi : i ≤ 5 := by decide) : W ^ i ≤ W ^ 5 := Nat.pow_le_pow_right (by omega) hi
  calc _ ≤ W * (W * (W * (2 * W * (2 * (2 * W) + 5)) + 2 * (2 * W) + 1) + 3 * (2 * W)) +
        W * (2 * W + W * (2 * W)) * W + (W ^ 2 * (2 * W) + 2 * W + 1) := by gcongr <;> omega
    _ ≤ _ := by linarith [pw 0, pw 1, pw 2, pw 3, pw 4]

theorem solveStatement : SolveStatement .mixed := by
  refine ⟨8, fun {lam s₀ M t n s Z T ε} sec hint hZ c _ D g hg hn hs hs₀ hM a _ => ?_⟩
  classical
  have ⟨N, hN⟩ : ∃ N, Fintype.card c.X = N := ⟨_, rfl⟩
  have N1 : 1 ≤ N := hN ▸ Fintype.card_pos_iff.2 ⟨a⟩
  have ⟨h, hh⟩ : ∃ h, h = lam + N + 5 := ⟨_, rfl⟩
  obtain ⟨fifth, slices, sum, big⟩ := slices_small N1 sec.two_le sec.one_le (hN ▸ hn)
  have small := sharing_small N1 sec.two_le sec.one_le hh fifth
  obtain ⟨b, runs, depth, err⟩ := exists_runs N1 (by omega : 1 ≤ Z)
  have := sec.one_le
  obtain ⟨find, total, long, count⟩ := runs_small (t := t) (n := n) (by omega) (by omega) (by omega) hZ (by omega)
    runs depth
  have square : (N + 1) ^ 2 * h = N * (N * h) + 2 * (N * h) + h := by ring
  have once : Z ^ 3 * s ^ 5 ≤ (N + 1) * (N * (Z ^ 3 * s ^ 5) + s) :=
    ((Nat.le_mul_of_pos_left _ N1).trans (Nat.le_add_right _ s)).trans (Nat.le_mul_of_pos_left _ N.succ_pos)
  obtain ⟨K⟩ := exists_binField (by omega : 1 ≤ h)
  obtain ⟨ξ⟩ : Nonempty (Option c.X ↪ K) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, hN, K.card]
    exact Nat.succ_le_of_lt ((Nat.lt_two_pow_self (n := N)).trans_le (Nat.pow_le_pow_right two_pos (by omega))))
  have lenPad : len (c.Pad K) = h + N * h := by simp [K.len_eq, hN]
  obtain ⟨pad, hpad, ht⟩ := sec.pads (.of (c.Pad K)) (lenPad.trans_le (by omega))
  have hG : HasCirc (fun (p : D × _) a => pad (g p.1 p.2 a)) (N * (h + N * h) * t + T) := by
    simpa only [len_fun, lenPad, hN] using (LocalCirc.pi fun a => ht.comp_proj (.apply a)).hasCirc.comp hg
  have hg' : HasCirc (fun p : (D × (c.X → c.X → K)) × (c.X → F2) =>
      c.opened ξ (fun a => pad (g p.1.1 p.2 a)) p.1.2 p.2) _ :=
    (Coord.hasCirc_opened ξ).comp ((hG.comp_proj (IsProj.id.fst.fst.prodMk IsProj.id.snd)).prodMk
      ((IsProj.id.fst.snd.prodMk IsProj.id.snd).hasCirc (s := 0)))
  have found := Coord.Finds.all (b := b) sec hint (E := K.str) (by rw [K.len_eq]; omega)
    (g := fun (d : D × (c.X → c.X → K)) z => c.opened ξ (fun a => pad (g d.1 z a)) d.2 z) hg'
    (by omega) (by simp only [len_prod, len_fun, K.len_eq, hN]; omega) (by omega) (by omega)
  rw [hN] at found
  have ideal := Coord.Finds.oneSided ξ hG (G := fun d z a => pad (g d z a)) (a₀ := a)
    (B := Finset.univ.image fun k => (pad k).1) (fun d z => Finset.mem_image.2 ⟨g d z a, Finset.mem_univ _, rfl⟩)
    (found.mono (Nat.mul_le_mul_left N find) le_rfl)
  have size : (N + 1) * (N * (h + N * h) * t + T + N * (Z ^ 3 * s ^ 5) + len D + (N + 1) ^ 2 * h + h + 1) ≤
      (N + 1) * (N * (Z ^ 3 * s ^ 5) + s) := Nat.mul_le_mul_left _ (by omega)
  rw [hN, K.len_eq] at ideal
  refine (ideal.unpad hpad ht (by rw [len_F2]; omega)).mono (by rw [lenPad, hN, mul_assoc 2, mul_assoc 2]; omega) ?_
  have image : ((Finset.univ.image fun k => (pad k).1).card : ℝ) / Fintype.card K ≤ 1 / 32 := by
    rw [K.card, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_cast
    calc _ ≤ 2 ^ lam * 2 ^ 5 := Nat.mul_le_mul_right _ (Finset.card_image_le.trans (by simp))
      _ ≤ _ := by rw [← pow_add, one_mul]; exact Nat.pow_le_pow_right two_pos (by omega)
  have count : (2 * N * N + 2 * N : ℝ) ≤ s ^ 8 := by exact_mod_cast count
  rw [hN]
  linarith [mul_le_mul_of_nonneg_right count hpad.nonneg]

end Pke.Kdm
end
end

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.Kdm

/-- Computing the keys of the pads from the entries and the headers. -/
theorem hasCirc_rekeyH {lam T : ℕ} {I D K : Type} [Fintype I] [Bits D] [Bits K] {key : K → Key lam} (hkey : IsProj key)
    {g : D → (I → F2) → I → K} (hg : HasCirc (fun p : D × _ => g p.1 p.2) T) :
    HasCirc (fun (p : (D × (I → F2 → Key lam)) × (I → F2)) a => key (g p.1.1 p.2 a) + p.1.2 a (p.2 a))
      (T + Fintype.card I * (4 * lam)) := by
  have old : HasCirc (fun p : (D × (I → F2 → Key lam)) × (I → F2) => g p.1.1 p.2) T :=
    hg.comp_proj (f := fun p : (D × (I → F2 → Key lam)) × (I → F2) => (p.1.1, p.2)) (by fun_prop)
  have one (a : I) : HasCirc (fun q : ((D × (I → F2 → Key lam)) × (I → F2)) × (I → K) => key (q.2 a) + q.1.1.2 a (q.1.2 a))
      (4 * lam) := by
    have := ((hkey.comp (f := fun q : ((D × (I → F2 → Key lam)) × (I → F2)) × (I → K) => q.2 a) (by fun_prop)).hasCirc (s := 0)).add
      (HasCirc.ite (c := fun q => q.1.2 a) (f := fun q => q.1.1.2 a 1) (g := fun q => q.1.1.2 a 0)
        (IsProj.hasCirc (s := 0) (by fun_prop)) (IsProj.hasCirc (s := 0) (by fun_prop)) (IsProj.hasCirc (s := 0) (by fun_prop)))
    refine (this.congr fun q => ?_).mono (le_of_eq ?_)
    · rcases F2.eq_zero_or_one (q.1.2 a) with h | h <;> simp [h]
    · simp only [len_fun, len_F2, Fintype.card_fin]; ring
  exact (old.share (HasCirc.pi_const one)).mono (by omega)

namespace Coord.Finds

variable {lam s₀ M t n s Z T b : ℕ} {ε : ℝ} (sec : SecH lam s₀ ε M t) (h : Notions.HintSolved n s Z)
  {I D : Type} [Fintype I] [Bits D] {E : Str} (hE : lam ≤ len E) {g : D → (I → F2) → I → E}
  (hg : HasCirc (fun p : D × _ => g p.1 p.2) T) (hI : Fintype.card I ≤ n) (hl : lam ≤ n)
  (hs : T + Fintype.card I * n * t + 6 * Fintype.card I * lam + len D ≤ s) (hM : 2 ^ b * n ≤ M)
  (hs₀ : 2 ^ b * (Z + (b + 2) ^ 2) + 1 ≤ s₀)

include sec h hE hg hI hl hs hM hs₀

theorem eachH (j : I) : (two I).Finds g (· j) (2 ^ b * (Z + (b + 2) ^ 2) + 2 * Fintype.card I * (2 ^ b * n) * t)
    ((1 - (1 / Z) ^ 2) ^ (2 ^ b - 1) + 2 * Fintype.card I * ε) := by
  have long : len (Fin (2 ^ b - 1) → Fin n → F2) ≤ 2 ^ b * n := by
    simpa using Nat.mul_le_mul_right n (Nat.sub_le _ 1)
  obtain ⟨Ω, _, _, dk, pad, hpad, ht⟩ := sec.pads (.of (Fin (2 ^ b - 1) → Fin n → F2)) (long.trans hM)
  obtain ⟨ι⟩ : Nonempty (Fin lam ↪ Idx E) := Function.Embedding.nonempty_of_card_le (by simpa [card_idx] using hE)
  let key (y : E) : Key lam := fun l => bit (ι l) y
  have hkey : IsProj key := by unfold key; fun_prop
  have ukey : law key = unif _ :=
    (law_comp (law_bijective (bitsEquiv E).bijective) fun v l => v (ι l)).trans (law_restrict ι.injective)
  refine (unpadH (c := two I) (g := g) hpad hkey ukey (.majority (S := Z) (η := 1 / Z) (by positivity) fun r => ?_)
    (by simpa using hs₀)).mono ?_ le_rfl
  · have slice : LocalCirc (fun (G : I → Key lam) a => pad (G a) r) t :=
      .pi fun a => (IsProj.apply r).comp_local (ht.comp_proj (.apply a))
    refine .of_hintSolved h (slice.hasCirc.comp (hasCirc_rekeyH hkey hg)) hI (le_trans (le_of_eq ?_) hs) j
    simp
    ring
  · have := sec.one_le
    have : lam ≤ 2 ^ b * n * t := hl.trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos b)).trans (Nat.le_mul_of_pos_right _ this))
    rw [mul_assoc (2 * _)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _

theorem allH : (two I).Finds g (fun z => z)
    (Fintype.card I * (2 ^ b * (Z + (b + 2) ^ 2) + 2 * Fintype.card I * (2 ^ b * n) * t))
    (Fintype.card I * ((1 - (1 / Z) ^ 2) ^ (2 ^ b - 1) + 2 * Fintype.card I * ε)) :=
  .pi (eachH sec h hE hg hI hl hs hM hs₀)

end Coord.Finds

theorem solveH : SolveStatementH .mixed := by
  refine ⟨8, fun {lam s₀ M t n s Z T ε} sec hint hZ c _ D g hg hn hs hs₀ hM a _ => ?_⟩
  classical
  have ⟨N, hN⟩ : ∃ N, Fintype.card c.X = N := ⟨_, rfl⟩
  have N1 : 1 ≤ N := hN ▸ Fintype.card_pos_iff.2 ⟨a⟩
  have ⟨h, hh⟩ : ∃ h, h = lam + N + 5 := ⟨_, rfl⟩
  obtain ⟨fifth, slices, sum, big⟩ := slices_small N1 sec.two_le sec.one_le (hN ▸ hn)
  have small := sharing_small N1 sec.two_le sec.one_le hh fifth
  obtain ⟨b, runs, depth, err⟩ := exists_runs N1 (by omega : 1 ≤ Z)
  have := sec.one_le
  obtain ⟨find, total, long, count⟩ := runs_small (t := t) (n := n) (by omega) (by omega) (by omega) hZ (by omega)
    runs depth
  have square : (N + 1) ^ 2 * h = N * (N * h) + 2 * (N * h) + h := by ring
  have once : Z ^ 3 * s ^ 5 ≤ (N + 1) * (N * (Z ^ 3 * s ^ 5) + s) :=
    ((Nat.le_mul_of_pos_left _ N1).trans (Nat.le_add_right _ s)).trans (Nat.le_mul_of_pos_left _ N.succ_pos)
  obtain ⟨K⟩ := exists_binField (by omega : 1 ≤ h)
  obtain ⟨ξ⟩ : Nonempty (Option c.X ↪ K) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, hN, K.card]
    exact Nat.succ_le_of_lt ((Nat.lt_two_pow_self (n := N)).trans_le (Nat.pow_le_pow_right two_pos (by omega))))
  have lenPad : len (c.Pad K) = h + N * h := by simp [K.len_eq, hN]
  obtain ⟨Ω, _, _, dk, pad, hpad, ht⟩ := sec.pads (.of (c.Pad K)) (lenPad.trans_le (by omega))
  have extra : 12 * (N * lam) ≤ n ∧ N * n * t + 2 * n ≤ n ^ 2 := by
    have ⟨W, hW⟩ : ∃ W, N + lam + t = W := ⟨_, rfl⟩
    rw [hW] at fifth
    have := sec.two_le
    have p2 : W ^ 2 ≤ W ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
    have p0 : W ^ 0 ≤ W ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
    have a1 : N * lam ≤ W ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have a2 : N * t ≤ W ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    refine ⟨by omega, ?_⟩
    calc N * n * t + 2 * n = (N * t + 2) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right _ (by rw [pow_zero] at p0; omega)
      _ = _ := (sq n).symm
  obtain ⟨extra, slices'⟩ := extra
  let g' (d : D × c.Mat lam) (z : c.X → F2) (a : c.X) : Key lam := g d.1 z a + d.2 a (z a)
  have hgk : HasCirc (fun p : (D × c.Mat lam) × (c.X → F2) => g' p.1 p.2) (T + N * (4 * lam)) :=
    hN ▸ hasCirc_rekeyH (key := fun k : Key lam => k) IsProj.id hg
  have lenMat : len (c.Mat lam) = N * (2 * lam) := by simp [hN]
  have m4 : N * (4 * lam) = 4 * (N * lam) := by ring
  have m2 : N * (2 * lam) = 2 * (N * lam) := by ring
  have m6 : 6 * N * lam = 6 * (N * lam) := by ring
  have hG : HasCirc (fun (p : (D × c.Mat lam) × _) a => pad (g' p.1 p.2 a)) (N * (h + N * h) * t + (T + N * (4 * lam))) := by
    simpa only [len_fun, lenPad, hN] using (LocalCirc.pi fun a => ht.comp_proj (.apply a)).hasCirc.comp hgk
  have hg' : HasCirc (fun p : ((D × c.Mat lam) × (c.X → c.X → K)) × (c.X → F2) =>
      c.opened ξ (fun a => pad (g' p.1.1 p.2 a)) p.1.2 p.2) _ :=
    (Coord.hasCirc_opened ξ).comp ((hG.comp_proj (IsProj.id.fst.fst.prodMk IsProj.id.snd)).prodMk
      ((IsProj.id.fst.snd.prodMk IsProj.id.snd).hasCirc (s := 0)))
  have found := Coord.Finds.allH (b := b) sec hint (E := K.str) (by rw [K.len_eq]; omega)
    (g := fun (d : (D × c.Mat lam) × (c.X → c.X → K)) z => c.opened ξ (fun a => pad (g' d.1 z a)) d.2 z) hg'
    (by omega) (by omega) (by rw [len_prod, len_prod, lenMat]; simp only [len_fun, K.len_eq, hN]; omega) (by omega) (by omega)
  rw [hN] at found
  have ideal := Coord.Finds.oneSided ξ hG (G := fun d z a => pad (g' d z a)) (a₀ := a)
    (B := Finset.univ.image fun k => (pad k).1) (fun d z => Finset.mem_image.2 ⟨g' d z a, Finset.mem_univ _, rfl⟩)
    (found.mono (Nat.mul_le_mul_left N find) le_rfl)
  have size : (N + 1) * (N * (h + N * h) * t + (T + N * (4 * lam)) + N * (Z ^ 3 * s ^ 5) + (len D + N * (2 * lam)) + (N + 1) ^ 2 * h + h + 1) ≤
      (N + 1) * (N * (Z ^ 3 * s ^ 5) + s) := Nat.mul_le_mul_left _ (by omega)
  rw [hN, K.len_eq, len_prod, lenMat] at ideal
  refine (Coord.Finds.unpadH (g := g) hpad (key := fun k : Key lam => k) IsProj.id law_id ideal
    (by rw [len_F2]; omega)).mono (by rw [hN, mul_assoc 2]; omega) ?_
  have image : ((Finset.univ.image fun k => (pad k).1).card : ℝ) / Fintype.card K ≤ 1 / 32 := by
    rw [K.card, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_cast
    calc _ ≤ 2 ^ lam * 2 ^ 5 := Nat.mul_le_mul_right _ (Finset.card_image_le.trans (by simp))
      _ ≤ _ := by rw [← pow_add, one_mul]; exact Nat.pow_le_pow_right two_pos (by omega)
  have count : (2 * N * N + 2 * N : ℝ) ≤ s ^ 8 := by exact_mod_cast count
  rw [hN]
  linarith [mul_le_mul_of_nonneg_right count sec.nonneg]

end Pke.Kdm
