import ApproximateObfuscation.Background.Attackers
import Shared.Cryptography.OneWay.Flatten

/-!
# Stretching a generator (Blum and Micali)

A generator that gains one bit gives any polynomial number of bits, when it is applied again and again to the rest of its own
output.
-/

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography Function

/-- `G` is efficient, and its output on a uniform seed looks uniform to the attackers. -/
structure Attackers.Generator (𝒜 : Attackers) {a : ℕ → ℕ} {Y : ℕ → Type} [∀ n, Coded (Y n)] [∀ n, Finite (Y n)]
    [∀ n, Nonempty (Y n)] (G : ∀ n, Str (a n) → Y n) : Prop where
  efficient : Efficient G
  secure : 𝒜.Indist (fun n => law (G n)) fun n => unif (Y n)

/-- The first `i` bits are those of `u`, and the others come from iterating `G` on the state `k`. -/
def streamAfter {K : Type} {m : ℕ} (G : K → K × F2) (i : ℕ) (u : Str m) (k : K) : Str m :=
  fun j => if j < i then u j else (G ((fun k => (G k).1)^[j - i] k)).2

theorem streamAfter_eq {K : Type} {m : ℕ} (G : K → K × F2) (i : Fin m) (u : Str m) (k : K) :
    streamAfter G i u k = streamAfter G (i + 1) (update u i (G k).2) (G k).1 := by
  funext j
  unfold streamAfter
  rcases lt_trichotomy j i with lt | rfl | gt
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), update_of_ne lt.ne]
  · simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), show j.val - i = j - (i + 1) + 1 by omega, iterate_succ_apply]

namespace Attackers.Generator

variable {𝒜 : Attackers} {a m : ℕ → ℕ} {X Y : ℕ → Type} [∀ n, Coded (X n)] [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
  [∀ n, Coded (Y n)] [∀ n, Finite (Y n)]

/-- The output may be rearranged. -/
theorem rearrange [∀ n, Nonempty (Y n)] {G : ∀ n, Str (a n) → X n} (h : 𝒜.Generator G) (φ : ∀ n, X n → Y n)
    (hφ : Efficient φ) (bijective : ∀ n, Bijective (φ n)) : 𝒜.Generator fun n k => φ n (G n k) :=
  ⟨by efficient [hφ.call, h.efficient.call], (h.secure.map hφ).congr (fun _ => rfl) fun n => (law_bijective (bijective n)).symm⟩

/-- In hybrid `i`, the first `i` bits are uniform. -/
theorem stream {G : ∀ n, Str (a n) → Str (a n) × F2} (h : 𝒜.Generator G) (ha : PTime enc a) (hm : PTime enc m) :
    𝒜.Generator fun n k => streamAfter (m := m n) (G n) 0 (fun _ => 0) k := by
  refine ⟨by unfold streamAfter; efficient [h.efficient.call], Indist.congr
    (h.secure.hybrid (fun n i => (unif (Str (a n))).bind fun k => law fun u : Str (m n) => streamAfter (G n) i u k) hm
      (fun n i y => law fun u : Str (m n) => streamAfter (G n) (i + 1) (update u i y.2) y.1)
      (by unfold streamAfter; efficient [h.efficient.call]) (fun n i => ?_) fun n i => ?_) (fun n => ?_) fun n => ?_⟩
  · exact Law.bind_congr _ fun k => law_congr fun u => streamAfter_eq ..
  · refine Law.ext' fun φ => ?_
    simp only [Law.ex_bind, ex_law, ex_unif_pair]
    refine Law.ex_congr _ fun k => ?_
    rw [Law.ex_comm, unif_fun, Law.ex_pi_update _ i]
  · exact Law.bind_congr _ fun k => (law_const (Ω := Str (m n)) _).symm
  · have all (u : Str (m n)) (k) : streamAfter (G n) (m n) u k = u := funext fun j => ite_eq_left j.2
    simp only [all, law_id, Law.bind_const]

/-- **From a gain of one bit to any space of bit strings.** -/
theorem into {G : ∀ n, Str (a n) → Str (a n + 1)} (h : 𝒜.Generator G) (ha : PTime enc a) [∀ n, Bits (Y n)]
    [∀ n, Coded (Idx (Y n))] [∀ n, AddCommGroup (Y n)] [∀ n, LinearBits (Y n)] (hY : PSpace enc Y) :
    ∃ G' : ∀ n, Str (a n) → Y n, 𝒜.Generator G' := by
  obtain ⟨m, φ, -, hm, -, read, -⟩ := exists_flattening Y hY
  have split := h.rearrange (fun _ y => (Fin.tail y, y ⟨0, Nat.succ_pos _⟩)) (by efficient) fun n =>
    bijective_iff_has_inverse.2 ⟨fun p => Fin.cons p.2 p.1, fun y => Fin.cons_self_tail y, fun _ => rfl⟩
  exact ⟨_, (split.stream ha hm).rearrange _ read fun n => (φ n).symm.bijective⟩

end Attackers.Generator

end ApproximateObfuscation
