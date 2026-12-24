import OilAndVinegar.Background.Lift
import OilAndVinegar.Background.Pseudorandom
import Shared.Cryptography.Definitions.Pseudorandomness

/-!
# Functions that look random on random inputs

Such a function still looks random on fewer inputs, if it reads only a part of its input, and if it returns only a part
of its output.
-/

noncomputable section
namespace OilAndVinegar
open Complexity Cryptography Filter

section OneLength
variable {K X Y A L L' : Type} [Finite L] [Finite L']

/-- Independent samples stay independent if each is processed with coins of its own. -/
theorem iid_bind_each (μ : Law X) (coins : Law A) (g : X → A → Y) :
    ((μ.iid L).bind fun x => (coins.iid L).map fun r u => g (x u) (r u)) = (μ.bind fun x => coins.map (g x)).iid L := by
  simp only [Law.iid, Law.pi_bind, Law.pi_map]

variable [Finite X] [Nonempty X]

/-- One uniform input with its value under `f`, for each element of `L`. For `L = Fin k` this is `examples k f`. -/
def samples (L : Type) [Finite L] (f : X → Y) : Law (L → X × Y) := law fun (x : L → X) u => (x u, f (x u))

theorem samples_eq_iid (f : X → Y) : samples L f = (law fun x => (x, f x)).iid L :=
  law_pi_eq_pi fun _ x => (x, f x)

theorem pseudorandom_fewer_samples [Bits X] [Bits Y] [Finite Y] [Nonempty Y] {keys : Law K} {f : K → X → Y} {size : ℕ}
    {ε : ℝ} (h : Pseudorandom (keys.bind fun k => samples L (f k)) size ε) (le : Nat.card L' ≤ Nat.card L) :
    Pseudorandom (keys.bind fun k => samples L' (f k)) size ε := by
  have := Fintype.ofFinite L
  have := Fintype.ofFinite L'
  obtain ⟨pick⟩ : Nonempty (L' ↪ L) := Function.Embedding.nonempty_of_card_le (by simpa using le)
  simpa only [Pseudorandom, Law.bind_map, samples_eq_iid, Law.pi_map_comp _ pick.injective, unif_map,
    law_restrict pick.injective] using Indist.map_proj h (f := fun s u => s (pick u)) (by fun_prop)

end OneLength

namespace LooksRandom
variable {K L X Y X' Y' A B : ℕ → Type} [∀ n, Finite (L n)] {keys : ∀ n, Law (K n)}
  [∀ n, Bits (X n)] [∀ n, Finite (X n)] [∀ n, Bits (Y n)] [∀ n, Finite (Y n)]

/-- Weak pseudorandomness passes to fewer samples. -/
theorem fewer_samples [∀ n, Nonempty (X n)] [∀ n, Nonempty (Y n)] {f : ∀ n, K n → X n → Y n}
    (h : LooksRandom fun n => (keys n).bind fun k => samples (L n) (f n k)) (L' : ℕ → Type) [∀ n, Finite (L' n)]
    (le : ∀ᶠ n in atTop, Nat.card (L' n) ≤ Nat.card (L n)) :
    LooksRandom fun n => (keys n).bind fun k => samples (L' n) (f n k) :=
  Indistinguishable.imp h (le.mono fun _ le _ _ h => pseudorandom_fewer_samples h le)

variable [∀ n, Coded (L n)] [∀ n, Coded (X n)] [∀ n, Coded (Idx (X n))] [∀ n, Coded (Y n)] [∀ n, Coded (Idx (Y n))]

/-- A reduction that treats the samples one at a time needs to be checked on one sample only. -/
theorem each_sample [∀ n, Nonempty (X n)] [∀ n, Nonempty (Y n)] [∀ n, Coded (A n)] {μ : ∀ n, K n → Law (X n)}
    {μ' : ∀ n, K n → Law (Y n)} (h : LooksRandom fun n => (keys n).bind fun k => (μ n k).iid (L n)) (hL : Listed enc L)
    (coins : ∀ n, Law (A n)) (g : ∀ n, X n → A n → Y n)
    (fast : PTime (ext enc fun n => X n × A n) fun p => g p.1 p.2.1 p.2.2)
    (real : ∀ᶠ n in atTop, ∀ k, ((μ n k).bind fun x => (coins n).map (g n x)) = μ' n k)
    (ideal : ∀ᶠ n in atTop, ((unif (X n)).bind fun x => (coins n).map (g n x)) = unif (Y n))
    (hA : Bounded enc A := by polytime) (hX : PSpace enc X := by polytime) (hY : PSpace enc Y := by polytime) :
    LooksRandom fun n => (keys n).bind fun k => (μ' n k).iid (L n) := by
  refine (OilAndVinegar.reduction h (fun n => (coins n).iid (L n)) (fun n x r u => g n (x u) (r u)) (by ptime)).imp ?_
  filter_upwards [real, ideal] with n real ideal size ε
  simp only [Law.bind_bind, unif_fun, iid_bind_each, real, ideal, imp_self]

/-- The same for a reduction that also has coins `shared` by all samples, and whose output on uniform samples need not
be uniform. -/
theorem each_sample_shared [∀ n, Nonempty (X n)] [∀ n, Coded (A n)] [∀ n, Coded (B n)] {μ : ∀ n, K n → Law (X n)}
    (h : LooksRandom fun n => (keys n).bind fun k => (μ n k).iid (L n)) (hL : Listed enc L) (shared : ∀ n, Law (B n))
    (coins : ∀ n, Law (A n)) (g : ∀ n, B n → X n → A n → Y n)
    (fast : PTime (ext enc fun n => B n × X n × A n) fun p => g p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hA : Bounded enc A := by polytime) (hB : Bounded enc B := by polytime) (hX : PSpace enc X := by polytime)
    (hY : PSpace enc Y := by polytime) :
    (fun n => (keys n).bind fun k => (shared n).bind fun b => ((μ n k).bind fun x => (coins n).map (g n b x)).iid (L n)) ≋
      fun n => (shared n).bind fun b => ((unif (X n)).bind fun x => (coins n).map (g n b x)).iid (L n) := by
  simpa only [Law.prod, Law.bind_map, Law.map_map, Law.bind_bind, unif_fun, Law.bind_comm (Law.pi _) (shared _),
    iid_bind_each] using OilAndVinegar.reduction h (fun n => (shared n).prod ((coins n).iid (L n)))
      (fun n x r u => g n r.1 (x u) (r.2 u)) (by ptime)

variable [∀ n, Bits (X' n)] [∀ n, Finite (X' n)] [∀ n, Coded (X' n)] [∀ n, Coded (Idx (X' n))]
  [∀ n, Bits (Y' n)] [∀ n, Finite (Y' n)] [∀ n, Coded (Y' n)] [∀ n, Coded (Idx (Y' n))]

/-- Weak pseudorandomness passes to larger inputs, of which the function reads a part `get`, and to a part `cut` of the
outputs. The reduction lifts each input over `get`. -/
theorem larger_inputs [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (X' n)] [∀ n, Nonempty (Y n)] [∀ n, Nonempty (Y' n)]
    {f : ∀ n, K n → X n → Y n} (h : LooksRandom fun n => (keys n).bind fun k => samples (L n) (f n k)) (hL : Listed enc L)
    (get : ∀ n, X' n → X n) (put : ∀ n, X n → X' n) (cut : ∀ n, Y n → Y' n)
    (add : ∀ n x x', get n (x + x') = get n x + get n x') (get_put : ∀ᶠ n in atTop, ∀ x, get n (put n x) = x)
    (uniform : ∀ᶠ n in atTop, law (cut n) = unif (Y' n))
    (fast : PTime (ext enc fun n => (X n × Y n) × X' n) fun p =>
      (lift (get p.1) (put p.1) p.2.1.1 p.2.2, cut p.1 p.2.1.2) := by polytime)
    (short : Bounded enc X' := by polytime) (before : PSpace enc fun n => X n × Y n := by polytime)
    (after : PSpace enc fun n => X' n × Y' n := by polytime) :
    LooksRandom fun n => (keys n).bind fun k => samples (L n) fun x => cut n (f n k (get n x)) := by
  simp only [samples_eq_iid] at h ⊢
  refine h.each_sample hL (fun n => unif (X' n)) (fun n s r => (lift (get n) (put n) s.1 r, cut n s.2)) fast ?_ ?_
    short before after
  · filter_upwards [get_put] with n get_put k
    ext ψ
    simpa [apply_lift (add n) (get_put _)] using
      ex_lift (φ := get n) (back := put n) fun x => ψ (x, cut n (f n k (get n x)))
  · filter_upwards [uniform] with n uniform
    ext ψ
    simp only [Law.ex_bind, Law.ex_map, ex_unif_pair, Law.ex_comm (unif (Y n))]
    rw [← ex_lift (φ := get n) (back := put n) fun x => (unif (Y' n)).ex fun y => ψ (x, y), ← uniform]
    rfl

end LooksRandom
end OilAndVinegar
