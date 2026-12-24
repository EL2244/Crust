import Vrf.Symmetric.Rows.Proof.AesCalls
import Vrf.Symmetric.Rows.Proof.Row
import Vrf.Symmetric.Ascon.Proof.Frame
/-! # The two AES rows are exact -/
noncomputable section
namespace Vrf.Symmetric.Rows.Aes
open Classical Common Vrf.Core Vole
variable {K In : Type} [Field K] [Algebra F2 K]

/-- The n wires from a on. -/
def part {A : Type} (w : ℕ → A) (a n : ℕ) : Fin n → A := fun i => w (a + i)
theorem has_part {w n m} {f : Fin m → F2} (h : Has w n (List.ofFn f)) : part w n m = f := funext (has_ofFn h)
theorem grid_part (w : ℕ → F2) : grid w 0 16 8 = known (part w 0 128) := by
  ext i j; simp only [known_bits, grid, wire, part, show 8 * i.val + j.val < 128 by omega, dite_true, zero_add]
theorem keys_part {w : ℕ → F2} {a b} (h : Zeros (keyChecks w (w <| a + ·) b)) (r) (hr : r ≤ 10) :
    wiredKeys w (w <| a + ·) b r = plainKeys 4 (wire (part w a 128)) r := by
  rw [keys_forces h hr, plainKeys_congr (key' := wire (part w a 128)) (by omega) fun i hi => by rw [wire, dif_pos hi]; rfl]
theorem keys_good {w : ℕ → F2} {a b} (h : Has w b (keyTrace (wire (part w a 128)))) : Zeros (keyChecks w (w <| a + ·) b) :=
  keys_honest (by
    rwa [keyTrace, plainKeys_congr (key' := wire (part w a 128)) (by omega) fun i hi => by rw [wire, dif_pos hi]; rfl])
theorem length_block {A} [CommRing A] [Algebra F2 A] (w : ℕ → A) (k a y n) : (block w k a y n).length = checks deep := length_encrypt ..
theorem length_sum {A} [CommRing A] [Algebra F2 A] (w : ℕ → A) (k l a b y n) : (sum w k l a b y n).length = 2 * checks l := by
  simp only [sum, List.length_append, length_encrypt]; omega
theorem length_mode {A} [CommRing A] [Algebra F2 A] (w : ℕ → A) (m l a b y n) : (mode w m l a b y n).length = checks l := length_encrypt ..
theorem length_blockTrace (k a) : (blockTrace k a).length = 320 := length_trace _ _ _ _ (by decide) rfl
theorem length_sumTrace (k) {l} (hl : (l.map Step.len).sum = 10) (a b) : (sumTrace k l a b).length = cost false l + cost true l := by
  have : l ≠ [] := by rintro rfl; simp at hl
  rw [sumTrace, List.length_append, length_trace _ _ _ _ this (by omega), length_trace _ _ _ _ this (by omega)]
theorem length_modeTrace {m l} (hl : (l.map Step.len).sum = m + 6) (a b k) : (modeTrace m l a b k).length = cost true l :=
  length_trace _ _ _ _ (by rintro rfl; simp at hl) (by omega)

/-! ## AES-sum -/
theorem zero_add_fun {A : Type} (w : ℕ → A) : (w <| 0 + ·) = w := funext fun _ => congrArg w (zero_add _)
theorem nat_sum (s : (aesSum In).St) : Natural 15 fun _ _ _ w => let k := wiredKeys w w 128
    sum w k deep s.h.1 s.h.2 s.y 448 ++ block w k s.d s.pk.2.1 1216 ++ block w k (s.d + one) s.pk.2.2 1536 := fun _ _ _ _ _ _ _ _ _ hw =>
  have k := Lr.wiredKeys hw hw 128
  Lr.append (Lr.append (Lr.sums hw k fits_deep ..) (Lr.block hw k fits_deep ..)) (Lr.block hw k fits_deep ..)
theorem nat_keys₀ : Natural 2 fun _ _ _ w => keyChecks w w 128 := fun _ _ _ _ _ _ _ _ _ hw => Lr.keyChecks hw hw _
theorem meets_sum (s : (aesSum In).St) (x) : (aesSumCircuit K).Meets s x ↔ let w := wire x; let k := wiredKeys w w 128
    Zeros (keyChecks w w 128) ∧ (Zeros (sum w k deep s.h.1 s.h.2 s.y 448) ∧ Zeros (block w k s.d s.pk.2.1 1216)) ∧
      Zeros (block w k (s.d + one) s.pk.2.2 1536) :=
  and_congr (nat_keys₀.meets x (length_keyChecks ..)) (((nat_sum s).meets x (by
    simp only [List.length_append, length_sum, length_block]; omega)).trans (zeros_append.trans (and_congr_left' zeros_append)))
theorem sum_exact : (aesSum In).Exact (aesSumCircuit K) 15 where
  graded := ⟨fun _ n => nat_keys₀.deg _, fun s n => (nat_sum s).deg _⟩
  honest s k v := by
    rw [meets_sum]
    intro w r
    have h : Has w 0 _ := has_string (ℓ := 128 + 1728) (by
      simp only [List.length_append, List.length_ofFn, length_keyTrace, length_sumTrace _ (l := deep) rfl, length_blockTrace]; decide)
    simp only [has_append, List.length_append, List.length_ofFn, length_keyTrace, length_sumTrace _ (l := deep) rfl, length_blockTrace,
      zero_add] at h
    obtain ⟨h1, ⟨⟨h2, h3⟩, h4⟩, h5⟩ := h
    have z := keys_good (w := w) (a := 0) (b := 128) (by rw [has_part h1]; exact h2)
    have e := keys_part z
    rw [zero_add_fun] at z e; rw [has_part h1] at e
    exact ⟨z, ⟨sum_honest e rfl v.2 h3, block_honest e v.1.1 h4⟩, block_honest e v.1.2 h5⟩
  forces s x h := by
    obtain ⟨a, ⟨b, c⟩, d⟩ := (meets_sum s x).1 h
    have e := keys_part (w := wire x) (a := 0) (b := 128) (by rw [zero_add_fun]; exact a)
    rw [zero_add_fun] at e
    exact ⟨_, ⟨block_forces e c, block_forces e d⟩, sum_forces e rfl b⟩

/-! ## The AES mode -/
theorem nat_mode (s : (aesMode In).St) : Natural 15 fun _ _ _ w => mode w 6 triples s.h.1 s.h.2 s.y 128 ++
    mode w 4 deep s.d.1.1 s.d.1.2 s.pk.2.1 512 ++ mode w 4 deep s.d.2.1 s.d.2.2 s.pk.2.2 832 := fun _ _ _ _ _ _ _ _ _ hw =>
  Lr.append (Lr.append (Lr.mode hw _ fits_triples ..) (Lr.mode hw _ fits_deep ..)) (Lr.mode hw _ fits_deep ..)
theorem meets_mode (s : (aesMode In).St) (x) : (aesModeCircuit K).Meets s x ↔ let w := wire x
    (Zeros (mode w 6 triples s.h.1 s.h.2 s.y 128) ∧ Zeros (mode w 4 deep s.d.1.1 s.d.1.2 s.pk.2.1 512)) ∧
      Zeros (mode w 4 deep s.d.2.1 s.d.2.2 s.pk.2.2 832) :=
  (and_iff_right fun n => Empty.elim n).trans (((nat_mode s).meets x (by
    simp only [List.length_append, length_mode]; omega)).trans (zeros_append.trans (and_congr_left' zeros_append)))
theorem mode_exact : (aesMode In).Exact (aesModeCircuit K) 15 where
  graded := ⟨fun _ n => Empty.elim n, fun s n => (nat_mode s).deg _⟩
  honest s k v := by
    rw [meets_mode]
    intro w
    have l₁ := length_modeTrace (m := 6) (l := triples) rfl; have l₂ := length_modeTrace (m := 4) (l := deep) rfl
    have h : Has w 0 _ := has_string (ℓ := 128 + 1024) (by simp only [List.length_append, List.length_ofFn, l₁, l₂]; decide)
    simp only [has_append, List.length_append, List.length_ofFn, l₁, l₂, zero_add] at h
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
    have e := has_part h1 ▸ grid_part w
    exact ⟨⟨mode_honest (.inr rfl) rfl e v.2 h2, mode_honest (.inl rfl) rfl e v.1.1.symm h3⟩, mode_honest (.inl rfl) rfl e v.1.2.symm h4⟩
  forces s x h := by
    obtain ⟨⟨a, b⟩, c⟩ := (meets_mode s x).1 h
    exact ⟨_, ⟨(mode_forces (.inl rfl) rfl (grid_part _) b).symm, (mode_forces (.inl rfl) rfl (grid_part _) c).symm⟩,
      mode_forces (.inr rfl) rfl (grid_part _) a⟩

theorem exacts : Exacts := fun _ _ _ _ => ⟨sum_exact, mode_exact⟩
theorem openings : Openings := fun In => by
  refine ⟨fun g y hy => ?_, fun g y hy => ?_⟩
  all_goals
    obtain ⟨k, -, hy⟩ := (mem_fixed_bind g).1 hy
    obtain ⟨s, -, hy⟩ := (mem_fixed_bind g).1 hy
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    exact ⟨rfl, rfl⟩
theorem lengths : Lengths := ⟨by decide, length_keyTrace, fun _ _ _ _ _ ne e => length_trace _ _ _ _ ne (by omega)⟩
end Vrf.Symmetric.Rows.Aes
