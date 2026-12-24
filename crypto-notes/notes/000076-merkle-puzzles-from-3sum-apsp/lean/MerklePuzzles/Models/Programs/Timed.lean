import MerklePuzzles.Cost.Sizes
import Shared.Complexity.WordRAM.Fast.Numbers

/-!
# Time `n ^ (a + o(1))` on the word RAM

The shared library measures the time of a program up to logarithmic factors (`WordRAM.Fast`). This file passes from such
bounds to exponents, for programs that are given the length `N` and the scale `n`. Exponents are kept by composition and
are added in a loop.
-/

noncomputable section
namespace MerklePuzzles.Programs
open Complexity
open WordRAM (Fits fits_mono IsBlank)

variable [Scale]

/-- The length of a problem. It is stored together with its scale. -/
structure Length where
  N : ℕ

instance : WordRAM.Stored Length := .comap fun l => (l.N, scale l.N)

variable {α β γ : Type} [WordRAM.Stored α] [WordRAM.Stored β] [WordRAM.Stored γ] {a b : ℝ} {m m' : ℕ → ℕ}
  {f f' : ℕ → α → β}

/-- One program computes `f N x` in time `n ^ (a + o(1))`, when `x` is in its memory. -/
def Timed (a : ℝ) (f : ℕ → α → β) : Prop :=
  ∃ T, Grows T a ∧ WordRAM.Fast (fun p : Length × α => T p.1.N) fun p => f p.1.N p.2

theorem exists_le_pow (h : Poly m) : ∃ c, ∀ N B, scale N + 2 ≤ B → m N ≤ B ^ (c + 1) :=
  h.exists_lt_pow.imp fun c h N B le =>
    (h N).le.trans ((Nat.pow_le_pow_left le c).trans (Nat.pow_le_pow_right (by omega) c.le_succ))

/-! ## Programs without loops -/

namespace Timed

/-- A computation of polylogarithmic time. -/
theorem instant {f : α → β} (h : WordRAM.Fast (fun _ => 0) f) : Timed 0 fun _ => f :=
  ⟨fun _ => 0, .const 0, h.comp (φ := fun p : Length × α => p.2) WordRAM.Fast.self.snd fun _ => le_rfl⟩

theorem length_and_scale : Timed 0 fun N (_ : α) => (N, scale N) :=
  have h : WordRAM.Fast (fun _ : Length × α => 0) fun p => p.1 := WordRAM.Fast.self.fst
  ⟨fun _ => 0, .const 0, h.same⟩

theorem nonneg : Timed a f → 0 ≤ a
  | ⟨_, grows, _⟩ => grows.nonneg

theorem mono : Timed a f → a ≤ b → Timed b f
  | ⟨T, grows, fast⟩, le => ⟨T, grows.mono le, fast⟩

theorem congr (h : Timed a f) (eq : ∀ N x, f N x = f' N x) : Timed a f' :=
  (funext fun N => funext (eq N) : f = f') ▸ h

/-- The bound on the time may be taken large enough to cover `m` further steps. -/
theorem covering (h : Timed a f) (hm : Grows m a) :
    ∃ T, Grows T a ∧ (∀ N, m N ≤ T N) ∧ WordRAM.Fast (fun p : Length × α => T p.1.N) fun p => f p.1.N p.2 := by
  obtain ⟨T, hT, fast⟩ := h
  exact ⟨fun N => T N + m N, .infer, fun _ => Nat.le_add_left .., fast.mono fun _ => Nat.le_add_right ..⟩

theorem pair {g : ℕ → α → γ} (hf : Timed a f) (hg : Timed a g) : Timed a fun N x => (f N x, g N x) := by
  obtain ⟨_, grows, hg⟩ := hg
  obtain ⟨T, grows, le, hf⟩ := hf.covering grows
  exact ⟨T, grows, WordRAM.Fast.pair hf (hg.mono fun _ => le _)⟩

theorem comp {g : ℕ → β → γ} (hg : Timed a g) (hf : Timed a f) : Timed a fun N x => g N (f N x) := by
  obtain ⟨_, grows, hg⟩ := hg
  obtain ⟨T, grows, le, hf⟩ := hf.covering grows
  exact ⟨T, grows,
    hg.comp (φ := fun p : Length × α => (p.1, f p.1.N p.2)) (WordRAM.Fast.pair WordRAM.Fast.self.fst hf) fun _ => le _⟩

/-- Follow `f` by a step of polylogarithmic time. -/
theorem map (hf : Timed a f) (g : β → γ) (hg : WordRAM.Fast (fun _ => 0) g := by fast) :
    Timed a fun N x => g (f N x) :=
  ((instant hg).mono hf.nonneg).comp hf

/-- Precede `f` by such a step. -/
theorem after (hf : Timed a f) (g : γ → α) (hg : WordRAM.Fast (fun _ => 0) g := by fast) :
    Timed a fun N x => f N (g x) :=
  hf.comp ((instant hg).mono hf.nonneg)

theorem withInput (hf : Timed a f) : Timed a fun N x => (x, f N x) :=
  ((instant WordRAM.Fast.self).mono hf.nonneg).pair hf

theorem ignoreInput {v : ℕ → β} (h : Timed a fun N (_ : Unit) => v N) : Timed a fun N (_ : α) => v N :=
  h.after (fun _ : α => ()) .unit

/-- The numbers that a program computes are polynomial in those that it is given. -/
theorem fits (h : Timed a f) : ∃ c, ∀ N x B, scale N + 2 ≤ B → Fits B x → Fits (B ^ c) (f N x) := by
  obtain ⟨T, hT, h⟩ := h
  obtain ⟨k, hk⟩ := exists_le_pow hT.poly
  obtain ⟨c, hc⟩ := h.fits (k + 1)
  refine ⟨c, fun N x B le fits => ?_⟩
  have more : B ≤ B ^ (k + 1) := Nat.le_self_pow k.add_one_ne_zero B
  have small : scale N ≤ B ^ (k + 1) := by omega
  exact hc (⟨N⟩, x) B ⟨by omega, ⟨⟨(le_scale N).trans small, small⟩, fits_mono fits more⟩, hk N B le⟩

theorem poly (h : Timed a fun N (_ : Unit) => m N) : Poly m := by
  obtain ⟨c, fits⟩ := h.fits
  exact (Poly.infer fun N => (scale N + 2) ^ c).of_le fun N => fits N () _ le_rfl trivial

end Timed

/-! ## Loops -/

/-- The limit of a loop: a number of at most `n ^ (a + o(1))` that a program computes from `N`. -/
structure Limit (m : ℕ → ℕ) (a : ℝ) : Prop where
  timed : Timed 0 fun N (_ : Unit) => m N
  grows : Grows m a

namespace Limit

theorem const (c : ℕ) : Limit (fun _ => c) 0 := ⟨.instant (.const c), .const c⟩

theorem mono (h : Limit m a) (le : a ≤ b) : Limit m b := ⟨h.timed, h.grows.mono le⟩

theorem add : Limit m a → Limit m' a → Limit (fun N => m N + m' N) a
  | ⟨h, _⟩, ⟨h', _⟩ => ⟨(h.pair h').map fun p => p.1 + p.2, .infer⟩

theorem mul : Limit m a → Limit m' b → Limit (fun N => m N * m' N) (a + b)
  | ⟨h, _⟩, ⟨h', _⟩ => ⟨(h.pair h').map fun p => p.1 * p.2, .infer⟩

theorem withInput (h : Limit m a) : Timed 0 fun N (x : α) => (x, m N) := h.timed.ignoreInput.withInput

end Limit

namespace Timed

/-- A loop of `m` rounds, whose state is `s N x i` after `i` of them. The numbers in the state must stay polynomial in
those of the input and in a polynomial bound `P`, so that they fit into words. -/
theorem loop (s : ℕ → α → ℕ → β) {step : ℕ → α × ℕ × β → β} (hm : Limit m a) (start : Timed 0 fun N x => s N x 0)
    (hstep : Timed b step) (succ : ∀ N x, ∀ i < m N, s N x (i + 1) = step N (x, i, s N x i))
    {P : ℕ → ℕ} (poly : Poly P) (c : ℕ) (short : ∀ N x B, P N ≤ B → Fits B x → ∀ i ≤ m N, Fits (B ^ c) (s N x i)) :
    Timed (a + b) fun N x => s N x (m N) := by
  obtain ⟨T, _, first⟩ := hm.timed.ignoreInput.pair start
  obtain ⟨C, hC, hstep⟩ := hstep
  have rounds := hm.grows
  have := rounds.nonneg
  have := hC.nonneg
  refine ⟨fun N => T N + (m N * C N + m N), .infer, ?_⟩
  refine WordRAM.Fast.forRange (fun (p : Length × α) i => s p.1.N p.2 i) (fun p i y => step p.1.N (p.2, i, y))
    (fun p _ => C p.1.N) (first.fst.mono fun _ => Nat.le_add_right ..) (first.snd.mono fun _ => Nat.le_add_right ..)
    ?short ?step (fun p => succ _ _) ?time
  case short =>
    obtain ⟨d, poly⟩ := exists_le_pow poly
    refine fun k => ⟨(k + 2) * (d + 1) * c, ?_⟩
    rintro p B admits _ ⟨i, le, rfl⟩
    have small : scale p.1.N ≤ B ^ k := admits.fits.1.2
    have pos : 0 < B ^ k := Nat.pow_pos (Nat.le_of_succ_le admits.two)
    have four : B ^ k * 2 ^ 2 ≤ B ^ (k + 2) := pow_add B k 2 ▸ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left admits.two 2)
    have more := Nat.le_self_pow d.add_one_ne_zero (B ^ (k + 2))
    rw [pow_mul, pow_mul]
    exact short _ _ _ (poly _ _ (by omega)) (fits_mono admits.fits.2 (by omega)) i le
  case step =>
    exact hstep.comp
      (φ := fun p : {p : Σ _ : Length × α, ℕ × β // p.2.1 < m p.1.1.N ∧ p.2.2 = s p.1.1.N p.1.2 p.2.1} =>
        (p.1.1.1, p.1.1.2, p.1.2)) (by fast) fun _ => le_rfl
  case time =>
    refine .of_le fun p => ?_
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_succ]
    omega

/-- A loop of quick rounds, in which no number exceeds both `P` and the numbers of the input. -/
theorem scan (s : ℕ → α → ℕ → β) {step : ℕ → α × ℕ × β → β} (hm : Limit m a) (start : Timed 0 fun N x => s N x 0)
    (hstep : Timed 0 step) (succ : ∀ N x, ∀ i < m N, s N x (i + 1) = step N (x, i, s N x i))
    {P : ℕ → ℕ} (poly : Poly P) (short : ∀ N x B, P N ≤ B → Fits B x → ∀ i ≤ m N, Fits B (s N x i)) :
    Timed a fun N x => s N x (m N) :=
  (loop s hm start hstep succ poly 1 (by simpa only [pow_one] using short)).mono (add_zero a).le

/-- Filling the first `m` entries of a blank array. -/
theorem fill {e : ℕ → α × ℕ → β} {blank : β} (isBlank : IsBlank blank) (hm : Limit m a) (he : Timed b e) :
    Timed (a + b) fun N x (i : ℕ) => if i < m N then e N (x, i) else blank := by
  have start : Timed 0 fun _ (_ : α) (_ : ℕ) => blank := instant (.blank fun _ => isBlank.const)
  have step : Timed b fun N (p : α × ℕ × (ℕ → β)) => Function.update p.2.2 p.2.1 (e N (p.1, p.2.1)) :=
    (he.after fun p : α × ℕ × (ℕ → β) => (p.1, p.2.1)).withInput.map fun p => Function.update p.1.2.2 p.1.2.1 p.2
  obtain ⟨c, short⟩ := he.fits
  refine loop (fun N x k i => if i < k then e N (x, i) else blank) hm (start.congr (by simp)) step
    (fun N x k _ => funext fun i => by simp only [Function.update_apply]; grind)
    (hm.grows.poly.add (.infer fun N => scale N + 2)) c fun N x B le fits t ht i => ?_
  dsimp only
  split_ifs
  · exact short N (x, i) B (by omega) ⟨fits, show i ≤ B by omega⟩
  · exact fits_mono isBlank.2 (Nat.zero_le _)

/-- Tabulating `m` numbers, each of which is quick to compute. -/
theorem take (hm : Limit m a) (e : ℕ → α → Words) (he : Timed 0 fun N (p : α × ℕ) => e N p.1 p.2) :
    Timed a fun N x => Words.take (m N) (e N x) :=
  (fill WordRAM.isBlank_zero hm he).mono (add_zero a).le

end Timed

end MerklePuzzles.Programs
