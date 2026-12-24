import SizeDepth.Uniform.Rules
import Shared.Complexity.Classes.Recognized
import Shared.Complexity.Math.F2
import Shared.Complexity.PolyTime.Binary.Nat

/-!
# Savitch's formula

A map takes `c` to `c'` in `2 ^ (k + 1)` steps if there is a midpoint that is `2 ^ k` steps from both. For a map on states of
`s` bits, this gives a uniform formula of depth `O(s²)` for the result of `2 ^ s` steps.
-/

noncomputable section

namespace SizeDepth

open Complexity

namespace Savitch

section Formula

variable {σ ι : Type} [Coded σ] {s : ℕ} {x : ι → Bool}

/-- The state whose code is a prefix of the lowest `s` binary digits of `m`, or `default` if there is none. -/
def nth (default : σ) (s m : ℕ) : σ := (ofPrefix σ ((List.range s).map m.testBit)).getD default

/-- Every state of at most `s` bits has a number below `2 ^ s`. -/
theorem exists_nth_eq (default : σ) {c : σ} (short : codeLength c ≤ s) : ∃ m < 2 ^ s, nth default s m = c := by
  let l := encode c ++ List.replicate (s - codeLength c) false
  have length : l.length = s := by rw [List.length_append, List.length_replicate, ← codeLength, Nat.add_sub_cancel' short]
  have digits : (List.range s).map (Nat.ofBits l.get).testBit = l :=
    List.ext_getElem (by simp [length]) fun i _ lt => by simp [lt]
  exact ⟨.ofBits l.get, (Nat.ofBits_lt_two_pow _).trans_eq (by rw [length]), by rw [nth, digits]; simp [l]⟩

/-- The disjunction of `f c` over all states `c` of at most `s` bits. -/
def anyState (default : σ) (s : ℕ) (f : σ → Expr Empty ι) : Expr Empty ι :=
  1 + .prodRange (2 ^ s) fun m => 1 + f (nth default s m)

open Classical in
/-- The formula which says that `2 ^ k` steps of `g` take `c` to `c'`. -/
def reaches (g : σ → σ) (s : ℕ) : (k : ℕ) → (c c' : σ) → Expr Empty ι
  | 0, c, c' => .const (g c = c')
  | k + 1, c, c' => anyState c s fun mid => reaches g s k c mid * reaches g s k mid c'

theorem decides_mul {a b : Expr Empty ι} {P Q : Prop} (ha : a.Decides x P) (hb : b.Decides x Q) :
    (a * b).Decides x (P ∧ Q) := fun γ => by
  rw [← ha γ, ← hb γ]
  exact F2.mul_eq_one_iff

theorem decides_anyState (short : ∀ c : σ, codeLength c ≤ s) {default : σ} {f : σ → Expr Empty ι} {P : σ → Prop}
    (h : ∀ c, (f c).Decides x (P c)) : (anyState default s f).Decides x (∃ c, P c) := fun γ => by
  have any (v : ℕ → F2) (n : ℕ) : 1 + ∏ m ∈ Finset.range n, (1 + v m) = 1 ↔ ∃ m < n, v m = 1 := by
    have step : ∀ a b : F2, 1 + a * (1 + b) = 1 ↔ 1 + a = 1 ∨ b = 1 := by decide
    induction n with
    | zero => exact iff_of_false (by rw [Finset.prod_range_zero]; decide) (by simp)
    | succ n ih => rw [Finset.prod_range_succ, step, Nat.exists_lt_succ_right]; exact or_congr_left ih
  simp only [anyState, Expr.eval_add, Expr.eval_one, Expr.eval_prodRange, any, h _ γ]
  refine ⟨fun ⟨_, _, holds⟩ => ⟨_, holds⟩, fun ⟨c, holds⟩ => ?_⟩
  obtain ⟨m, lt, eq⟩ := exists_nth_eq default (short c)
  exact ⟨m, lt, eq ▸ holds⟩

theorem decides_reaches (short : ∀ c : σ, codeLength c ≤ s) (g : σ → σ) (k : ℕ) (c c' : σ) :
    (reaches g s k c c').Decides x (g^[2 ^ k] c = c') := by
  induction k generalizing c c' with
  | zero => intro γ; simp [reaches]
  | succ k ih =>
    refine fun γ => (decides_anyState short (fun mid => decides_mul (ih c mid) (ih mid c')) γ).trans ?_
    rw [Nat.pow_succ, Nat.mul_two, Function.iterate_add_apply]
    simp

theorem cost_anyState_le {default : σ} {f : σ → Expr Empty ι} {r d : ℕ} (h : ∀ c, (f c).cost r ≤ r * d) :
    (anyState default s f).cost r ≤ r * (s + 2 + d) := by
  have := Expr.cost_prodRange_le (f := fun m => 1 + f (nth default s m)) (s := r) (c := r + r * d) (k := s) le_rfl
    fun m _ => by simpa using h _
  simp only [anyState, Expr.cost_add, Expr.cost_one, Nat.mul_add]
  omega

theorem cost_reaches_le (g : σ → σ) (r k : ℕ) (c c' : σ) :
    (reaches g s k c c' : Expr Empty ι).cost r ≤ r * (k * (s + 3)) := by
  induction k generalizing c c' with
  | zero => simp [reaches]
  | succ k ih =>
    refine (cost_anyState_le (d := 1 + k * (s + 3)) fun mid => ?_).trans_eq (by ring)
    rw [Expr.cost_mul, Nat.mul_add r, Nat.mul_one]
    exact Nat.add_le_add_left (max_le (ih ..) (ih ..)) r

/-- A run on states of `s` bits that ever comes to rest does so within `2 ^ s` steps. -/
theorem iterate_two_pow_eq (short : ∀ c : σ, codeLength c ≤ s) {g : σ → σ} {c : σ} {t : ℕ}
    (rest : g (g^[t] c) = g^[t] c) : g^[2 ^ s] c = g^[t] c := by
  classical
  have stays (j : ℕ) : g^[j + t] c = g^[t] c := by rw [Function.iterate_add_apply, Function.iterate_fixed rest]
  -- The images of the run under `g` shrink to the last state, and they can shrink at most `2 ^ s` times.
  let run := {x ∈ (Finset.range (2 ^ s)).image (nth c s) | ∃ i, g^[i] c = x}
  have mem (x) : x ∈ run ↔ ∃ i, g^[i] c = x := by simp [run, exists_nth_eq c (short x)]
  have few : run.card ≤ 2 ^ s := (Finset.card_filter_le ..).trans (Finset.card_image_le.trans_eq (Finset.card_range _))
  obtain ⟨n, le, stable⟩ := run.image_iterate_stabilises_le_card (f := g) fun x hx =>
    let ⟨i, eq⟩ := (mem x).1 hx
    (mem _).2 ⟨i + 1, by rw [Function.iterate_succ_apply', eq]⟩
  have late := Finset.mem_image_of_mem g^[2 ^ s] ((mem c).2 ⟨0, rfl⟩)
  rw [stable _ (le.trans few), ← stable (n + t) (by omega), Finset.mem_image] at late
  obtain ⟨x, hx, eq⟩ := late
  obtain ⟨i, rfl⟩ := (mem x).1 hx
  rw [← eq, ← Function.iterate_add_apply, Nat.add_right_comm, stays]

end Formula

variable {Ω : Type} {σ ι : Ω → Type} [∀ ω, Coded (σ ω)] [∀ ω, Coded (ι ω)] {e : Ω → Tree} {s : Ω → ℕ}
  {c : ∀ ω, σ ω} {g : ∀ ω, σ ω → σ ω}

theorem uniform_anyState {f : ∀ ω, σ ω → Expr Empty (ι ω)} (hσ : Recognized e σ) (hc : PTime e c) (hs : PTime e s)
    (hf : Uniform (ext e σ) fun p => f p.1 p.2) : Uniform e fun ω => anyState (c ω) (s ω) (f ω) := by
  have state : PTime (ext e fun _ => Binary ℕ) fun p => nth (c p.1) (s p.1) p.2.val := by unfold nth; polytime
  have term := hf.pull (fun p : Σ _ : Ω, Binary ℕ => ⟨p.1, nth (c p.1) (s p.1) p.2.val⟩) (ptree_ext.node state)
  exact Uniform.one.add (.prodRange (f := fun ω m => 1 + f ω (nth (c ω) (s ω) m)) (.powNat (.const 2) hs)
    (Uniform.one.add term))

theorem uniform_reaches (hσ : Recognized e σ) (small : Bounded e σ) (hs : PTime e s)
    (hg : PTime (ext e σ) fun p => g p.1 p.2) :
    Uniform (ext e fun ω => Fin (s ω + 1) × σ ω × σ ω) fun p =>
      (reaches (g p.1) (s p.1) p.2.1 p.2.2.1 p.2.2.2 : Expr Empty (ι p.1)) := by
  classical
  refine Uniform.of_equations (F := fun ω (a : Fin (s ω + 1) × σ ω × σ ω) => reaches (g ω) (s ω) a.1 a.2.1 a.2.2)
    (fun ω a => if a.1.val = 0 then .const (g ω a.2.1 = a.2.2) else anyState a.2.1 (s ω) fun mid =>
      .var (.inr (⟨a.1 - 1, by omega⟩, a.2.1, mid)) * .var (.inr (⟨a.1 - 1, by omega⟩, mid, a.2.2))) ?_ ?_ (by ptime) ?_
  · rintro ω ⟨⟨_ | k, _⟩, c, c'⟩ <;> simp [reaches, anyState]
  · intro ω a a'
    split <;> nofun
  · ptime [uniform_anyState]

end Savitch

open Savitch in
/-- Suppose that a polynomial-time map on states of `s` bits comes to rest, after any number of steps. Then a
polynomial-time property of the last state is decided by uniform formulas of depth `O(s²)`. -/
theorem Definable.iterate {Ω ι : Type} [Coded ι] {σ : Ω → Type} [∀ ω, Coded (σ ω)] {e : Ω → Tree} (x : Ω → ι → Bool)
    {s t : Ω → ℕ} {c : ∀ ω, σ ω} {g : ∀ ω, σ ω → σ ω} {P : ∀ ω, σ ω → Prop} (hσ : Recognized e σ) (hs : PTime e s)
    (short : ∀ ω (c : σ ω), codeLength c ≤ s ω) (hc : PTime e c) (hg : PTime (ext e σ) fun p => g p.1 p.2)
    (hP : PDec (ext e σ) fun p => P p.1 p.2) (rest : ∀ ω, g ω ((g ω)^[t ω] (c ω)) = (g ω)^[t ω] (c ω)) :
    Definable e (fun ω => P ω ((g ω)^[t ω] (c ω))) Empty x (fun ω => s ω ^ 2) fun _ => 0 := by
  classical
  have small : Bounded e σ := ⟨s, hs.pbound, fun ω c => (codeLength_eq_size c).symm.trans_le (short ω c)⟩
  refine ⟨fun ω => anyState (c ω) (s ω) fun last => reaches (g ω) (s ω) (s ω) (c ω) last * .const (P ω last), 5, ?_,
    fun ω γ => ?_, fun ω r => ?_⟩
  · exact uniform_anyState hσ hc hs <| Uniform.mul ((uniform_reaches (ι := fun _ => ι) hσ small hs hg).pull
      (fun p : Σ ω, σ ω => ⟨p.1, Fin.last _, c p.1, p.2⟩)
      (ptree_ext.node (PTime.pair hs.weaken.finLast (.pair hc.weaken .var)))) (.bit (.decide hP))
  · refine (decides_anyState (short ω) (fun last => decides_mul (Q := P ω last) (b := .const (P ω last))
      (decides_reaches (short ω) (g ω) (s ω) (c ω) last) fun _ => by simp) γ).trans ?_
    simp [iterate_two_pow_eq (short ω) (rest ω)]
  · refine (cost_anyState_le (d := 1 + s ω * (s ω + 3)) fun last => ?_).trans ?_
    · simpa [Nat.mul_add r] using cost_reaches_le (g ω) r (s ω) (c ω) last
    · simp only [Nat.add_zero, Nat.mul_left_comm 5]
      exact Nat.mul_le_mul_left r (by nlinarith [Nat.le_mul_self (s ω)])

end SizeDepth
