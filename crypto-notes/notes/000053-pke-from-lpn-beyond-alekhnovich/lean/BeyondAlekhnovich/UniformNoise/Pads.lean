import BeyondAlekhnovich.UniformNoise.BorderPads
import BeyondAlekhnovich.UniformNoise.TopUp
import BeyondAlekhnovich.Garbling.Hiding

/-!
# Input pads with uniform noise (Proposition 10.1(b))

After garbling, the noise consists of uniform products and of the noises of some input pads. We make the latter
uniform too, which is possible because an input pad need not have a pseudorandom list. We absorb first, where the paper
absorbs last.

1. Absorbing (Lemma 12.2) on both arms makes the noise uniform inside a secret border.
2. A random compression makes the border uniform, given the ranks of its two arms.
3. These ranks are still secret and unknown to us. A few more secret bits raise them to a fixed value.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

/-- A random surjective linear map may be applied to a pad. -/
theorem HasPad.map {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module F2 (V n)] [∀ n, Bits (V n)] [∀ n, Finite (V n)]
    [hV : PolySpace V] {W : ℕ → Type} [∀ n, AddCommGroup (W n)] [∀ n, Module F2 (W n)] [∀ n, Bits (W n)]
    [∀ n, Finite (W n)] [hW : PolySpace W] {A : ℕ → Type} {k : ℕ → ℕ} {noise : ∀ n, Law (V n)} (h : HasPad k noise)
    (hk : PolyBounded k) (σ : ∀ n, Law (A n)) (Λ : ∀ n, A n → V n →ₗ[F2] W n)
    (onto : ∀ᶠ n in atTop, ∀ a ∈ (σ n).support, Function.Surjective (Λ n a)) :
    HasPad k fun n => (σ n).bind fun a => (noise n).map (Λ n a) := by
  obtain ⟨pad, marginal, looks⟩ := h
  obtain rfl := funext marginal
  have := PolyCard.fin hk; have := hV.linear; have := hW.linear
  refine ⟨fun n => (σ n).bind fun a => (pad n).map (PadData.image (Λ n a)), fun n => Law.ext' fun _ => rfl, ?_⟩
  refine (LooksUniformGiven.bind σ (μ := fun n a => (pad n).map fun x => PadData.view (PadData.image (Λ n a) x))
    fun a ha => ?_).of_eq fun n => Law.ext' fun _ => rfl
  exact (looks.transform (fun n G i => Λ n (a n) (G i)) (fun _ _ => 0) (fun n => Λ n (a n))
    (fun _ => degLE_of_affine (.pi fun i => .linearMap _ (.apply i))) (fun _ => .const 0)
    (onto.mono fun n onto => onto _ (ha n))).of_eq fun n => by simp only [PadData.view_image, Law.map_map, add_zero]; rfl

theorem close_add_law {V : Type} [AddCommGroup V] {μ μ' : Law V} {ε : ℝ} (h : Close ε μ μ') (ν : Law V) :
    Close ε (μ + ν) (μ' + ν) := h.bind_left _

/-- Steps 2 and 3: from a secret border to uniform noise on slightly smaller matrices. -/
theorem HasCosetPad.uniform_noise {k w : ℕ → ℕ} {d m : ℕ} (hk : PolyBounded k) (small : ∀ᶠ n in atTop, w n < 2 ^ n)
    (pos : 0 < m) (h : HasCosetPad (V := fun n => Fin (n ^ d) → Mat (n ^ (m + 1))) k fun n S F =>
      F = 0 ∧ ∃ P : Arms (n ^ (m + 1)) (w n) (w n), S = insideBorder (n ^ d) P) :
    ∃ noise, HasPad (fun n => k n + n + n) noise ∧
      ∀ᶠ n in atTop, Close (1 / 2 ^ n + 1 / 2 ^ n) (noise n) (uniformBorder (n ^ d) (n ^ m) (w n) (w n)) := by
  obtain ⟨noise, pad, cosets⟩ := h
  have (n : ℕ) := RandomCoset.exists_law (noise n) fun S F =>
    F = 0 ∧ ∃ P : Arms (n ^ (m + 1)) (w n) (w n), S = insideBorder (n ^ d) P
  choose ρ eq form using this
  obtain ⟨σ, compression⟩ := Filter.skolem.1 ((eventually_ge_atTop 2).mono fun n hn =>
    exists_compression (N := n ^ m) (N' := n ^ (m + 1)) hn
      (by have := Nat.le_self_pow pos.ne' n; have := Nat.mul_le_mul_left (n ^ m) hn; rw [pow_succ]; omega) (n ^ d) (w n))
  -- The ranks `r` of the secret border `x`.
  obtain ⟨r, ranks⟩ := (Filter.skolem (P := fun n (r : _ → ℕ × ℕ) => ∀ x ∈ (ρ n).support, (r x).1 ≤ w n ∧ (r x).2 ≤ w n ∧
    Close (1 / 2 ^ n + 1 / 2 ^ n) ((σ n).bind fun M => (uniformCoset x.1 x.2).map (compress M))
      (uniformBorder (n ^ d) (n ^ m) (r x).1 (r x).2))).1 (by
    filter_upwards [cosets, compression] with n cosets ⟨_, close⟩
    choose u hu v hv close using close
    choose! zero P border using form n cosets
    exact ⟨fun x => (u (P x), v (P x)), fun x hx => ⟨hu _, hv _, by rw [zero x hx, border x hx]; exact close _⟩⟩)
  have compressed : HasPad k fun n => (ρ n).bind fun x => (σ n).bind fun M => (uniformCoset x.1 x.2).map (compress M) := by
    simpa only [eq, Law.bind_map, Law.bind_comm (σ _) (ρ _)] using
      pad.map hk σ (fun _ => compress) (compression.mono fun _ => And.left)
  have rows := compressed.add_hidden
    ((hiddenNoise_copies fun n => oneRow (n ^ d) (n ^ m)).comp fun n x => w n - (r n x).1) hk .id
  refine ⟨_, rows.add_hidden ((hiddenNoise_copies fun n => oneColumn (n ^ d) (n ^ m)).comp fun n x => w n - (r n x).2)
    (hk.add .id) .id, ?_⟩
  filter_upwards [ranks, small] with n ranks small
  rw [← Law.bind_const (ρ n) (uniformBorder (n ^ d) (n ^ m) (w n) (w n))]
  refine .bind_support _ fun x hx => ?_
  obtain ⟨hu, hv, close⟩ := ranks x hx
  refine (congrArg (Close _ _) ?_).mp (close_add_law (close_add_law close _) _)
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), add_assoc, ← uniformBorder_eq_smul, uniformBorder_add,
    Nat.add_sub_cancel' hu, Nat.add_sub_cancel' hv]

/-- **Proposition 10.1(b).** The noise is within statistical distance `2 / 2 ^ n` of a uniform product, and the length of
the secret depends only on the width of the border. -/
theorem uniform_pads (hard : Assumption) (θ : ℕ) : ∃ k, ∀ d, ∀ᶠ u in atTop, ∀ m, m = u + θ →
    ∃ noise, HasPad (· ^ k) noise ∧
      ∀ᶠ n in atTop, Close (1 / 2 ^ n + 1 / 2 ^ n) (noise n) (uniformBorder (n ^ d) (n ^ m) (n ^ u) (n ^ u)) := by
  obtain ⟨k, hk, pads⟩ := border_pads hard (θ + 2)
  obtain ⟨k', longer⟩ := polyBounded_iff_eventually.1 ((hk.add .id).add .id)
  refine ⟨k', fun d => ?_⟩
  obtain ⟨u₀, pads⟩ := eventually_atTop.1 (pads d)
  filter_upwards [eventually_gt_atTop u₀] with u hu m hm
  obtain ⟨u, rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
  obtain ⟨noise, pad, close⟩ := HasCosetPad.uniform_noise (w := fun n => n ^ (u + 1)) hk
    (by growth) (by omega) (pads u (by omega) (m + 1) (by omega))
  exact ⟨noise, pad.mono (PolyBounded.id.pow k') longer, close⟩

end BeyondAlekhnovich
