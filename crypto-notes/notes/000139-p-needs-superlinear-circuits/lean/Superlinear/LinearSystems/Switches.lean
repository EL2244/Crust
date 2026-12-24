import Superlinear.LinearSystems.Grid
import Superlinear.Predictors.Butterfly
import Superlinear.Gates.Numbers
import Shared.Complexity.DataMovement.Pratt

/-! # Setting the switches (Lemma 21.2)

An address has `r` digits of `d` bits, and a butterfly permutation changes one digit at a time. For each digit we sort
every line in its direction by the sort keys. The exchanges that the sorting network makes, done in the opposite order,
carry out that part of the permutation. The keys are as short as a digit, so a circuit finds the exchanges with a number
of gates for each switch that is polynomial in `d`.

The paper sorts with Batcher's network. We use Pratt's, which the shared library has. It sorts `2 ^ d` keys in `d * d`
layers, and in each layer a key is exchanged, if at all, with a key at one fixed distance. -/

noncomputable section
namespace Superlinear.LinearSystems
open Complexity Finset

variable {T : Type} {r d : ℕ}

/-! ## Sorting a permutation -/

/-- If all keys are distinct, then every key occurs, and the network takes it to the place with its number. -/
theorem passes_eq_binEquiv {keys : Fin (2 ^ d) → Word d} (distinct : Function.Injective keys) (i : Fin (2 ^ d)) :
    Pratt.passes num d (d * d) keys i = binEquiv d i := by
  obtain ⟨⟨π, permuted⟩, sorted⟩ := Pratt.passes_spec num le_rfl keys (le_refl (d * d))
  generalize Pratt.passes num d (d * d) keys = result at permuted sorted
  have increasing : StrictMono fun i => num (result i) :=
    (sorted 0 0 (by omega)).monotone.strictMono_of_injective fun i j same =>
      π.injective (distinct (by rw [← permuted, ← permuted, num_injective same]))
  exact (Equiv.symm_apply_eq _).1 (StrictMono.apply_eq (f := fun i => (binEquiv d).symm (result i)) increasing)

/-! ## Lines -/

/-- Place number `i` on the line through `p` in the direction of digit `s`. -/
def line (s : Fin r) (p : Position T r d) (i : Fin (2 ^ d)) : Position T r d :=
  (p.1, Function.update p.2 s (binEquiv d i))

/-- The place of `p` itself on that line. -/
def placeOnLine (s : Fin r) (p : Position T r d) : Fin (2 ^ d) := (binEquiv d).symm (p.2 s)

@[simp] theorem line_line (s : Fin r) (p : Position T r d) (i : Fin (2 ^ d)) : line s (line s p i) = line s p := by
  funext j
  simp [line]

@[simp] theorem placeOnLine_line (s : Fin r) (p : Position T r d) (i : Fin (2 ^ d)) :
    placeOnLine s (line s p i) = i := by
  simp [line, placeOnLine]

@[simp] theorem line_placeOnLine (s : Fin r) (p : Position T r d) : line s p (placeOnLine s p) = p := by
  simp [line, placeOnLine]

theorem eq_of_line_eq {s : Fin r} {p q : Position T r d} (same : line s p = line s q) (digit : p.2 s = q.2 s) :
    p = q := by
  rw [← line_placeOnLine s p, same, placeOnLine, digit, ← placeOnLine, line_placeOnLine]

/-- A permutation along digit `s` keeps every position on its line. -/
theorem line_symm_apply {s : Fin r} {σ : Equiv.Perm (Position T r d)} (along : AlongDigit s σ) (p : Position T r d) :
    line s (σ.symm p) = line s p := by
  obtain ⟨list, others⟩ := along (σ.symm p)
  rw [σ.apply_symm_apply] at list others
  refine funext fun i => Prod.ext list.symm (funext fun s' => ?_)
  by_cases h : s' = s
  · simp [line, h]
  · simp [line, h, others s' h]

/-! ## Sorting all lines in one direction -/

/-- The position with which `p` exchanges its entry, when all lines in the direction `s` pass the layer that compares
keys at the distance `h`. It is `p` if there is no exchange. -/
def exchangeAlong (s : Fin r) (h : ℕ) (keys : Position T r d → Word d) (p : Position T r d) : Position T r d :=
  line s p (Pratt.partner num h (fun i => keys (line s p i)) (placeOnLine s p))

/-- The keys after `c` layers of the sorting network. The layers act in decreasing order of their numbers. -/
def keysAfter (s : Fin r) (keys : Position T r d → Word d) : (c : ℕ) → Position T r d → Word d
  | 0 => keys
  | c + 1 => fun p => keysAfter s keys c (exchangeAlong s (Pratt.distance d (d * d - (c + 1))) (keysAfter s keys c) p)

/-- On each line this is Pratt's network. -/
theorem keysAfter_line (s : Fin r) (keys : Position T r d → Word d) (p : Position T r d) (c : ℕ) :
    (fun i => keysAfter s keys c (line s p i)) = Pratt.passes num d c fun i => keys (line s p i) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Pratt.passes, ← ih]
    funext i
    simp only [keysAfter, exchangeAlong, line_line, placeOnLine_line, Pratt.pass]

/-- The sort keys that describe the switches `σ`. For the digit `s`, the key at a position is that digit of the position
which `σ s` takes there. -/
def origins (σ : Switches T r d) (s : Fin r) (p : Position T r d) : Word d := ((σ s).1.symm p).2 s

/-- Sorting takes every key back to its origin. -/
theorem keysAfter_origins (σ : Switches T r d) (s : Fin r) (p : Position T r d) :
    keysAfter s (origins σ s) (d * d) p = p.2 s := by
  have distinct : Function.Injective fun i => origins σ s (line s p i) := fun i j equal => by
    have same : line s p i = line s p j := (σ s).1.symm.injective <|
      eq_of_line_eq (s := s) (by simp only [line_symm_apply (σ s).2, line_line]) equal
    rw [← placeOnLine_line s p i, same, placeOnLine_line]
  have sorted := congrFun (keysAfter_line s (origins σ s) p (d * d)) (placeOnLine s p)
  rwa [passes_eq_binEquiv distinct, line_placeOnLine, placeOnLine, Equiv.apply_symm_apply] at sorted

/-! ## The whole network

It has `d * d` layers for each digit. Layer number `d * d * s + j` is layer `j` of the sorting network for digit `s`. -/

/-- A setting of the network gives, for each layer, the keys that the layer compares. -/
abbrev Settings (T : Type) (r d : ℕ) : Type := Fin (r * (d * d)) → Position T r d → Word d

/-- The digit along which a layer acts. -/
def layerDigit (l : Fin (r * (d * d))) : Fin r := l.divNat

/-- The setting that results from sorting by the given keys. -/
def settings (keys : Fin r → Position T r d → Word d) : Settings T r d := fun l =>
  keysAfter (layerDigit l) (keys (layerDigit l)) (d * d - (l % (d * d) + 1))

/-- What layer `l` of the network does to a position. -/
def layer (S : Settings T r d) (l : ℕ) (p : Position T r d) : Position T r d :=
  if h : l < r * (d * d) then exchangeAlong (layerDigit ⟨l, h⟩) (Pratt.distance d (l % (d * d))) (S ⟨l, h⟩) p else p

theorem layer_settings (keys : Fin r → Position T r d → Word d) (s : Fin r) {j : ℕ} (hj : j < d * d) :
    layer (settings keys) (d * d * s + j) =
      exchangeAlong s (Pratt.distance d j) (keysAfter s (keys s) (d * d - (j + 1))) := by
  obtain ⟨digit, number⟩ : (d * d * s + j) / (d * d) = s ∧ (d * d * s + j) % (d * d) = j :=
    (Nat.div_mod_unique (by omega)).2 ⟨by omega, hj⟩
  have inside : d * d * s + j < r * (d * d) := (Nat.div_lt_iff_lt_mul (by omega)).1 (digit.trans_lt s.2)
  funext p
  rw [layer, dite_eq_left inside, settings, show layerDigit ⟨_, inside⟩ = s from Fin.ext digit]
  simp only [number]

/-- The layers for the digit `s` undo the sorting, so they carry out layer `s` of the butterfly. -/
theorem route_digit (σ : Switches T r d) (s : Fin r) (p : Position T r d) :
    route (layer (settings (origins σ))) (d * d * s) (d * d) p = (σ s).1 p := by
  let path (j : ℕ) := route (layer (settings (origins σ))) (d * d * s) j p
  -- The path stays on the line of `p`, and it retraces the way of the key that sorting takes to `p`.
  have follows (j : ℕ) (hj : j ≤ d * d) :
      line s (path j) = line s p ∧ keysAfter s (origins σ s) (d * d - j) (path j) = p.2 s := by
    induction j with
    | zero => exact ⟨rfl, keysAfter_origins σ s _⟩
    | succ j ih =>
      obtain ⟨same, key⟩ := ih (by omega)
      rw [show d * d - j = d * d - (j + 1) + 1 by omega, keysAfter,
        show d * d - (d * d - (j + 1) + 1) = j by omega] at key
      rw [show path (j + 1) = _ from route_succ _ _ j p, layer_settings _ s hj]
      exact ⟨(line_line _ _ _).trans same, key⟩
  obtain ⟨same, key⟩ := follows (d * d) le_rfl
  rw [Nat.sub_self] at key
  exact (Equiv.symm_apply_eq _).1 (eq_of_line_eq ((line_symm_apply (σ s).2 _).trans same) key)

/-- **The network carries out the butterfly permutation.** -/
theorem route_layer (σ : Switches T r d) (p : Position T r d) :
    route (layer (settings (origins σ))) 0 (r * (d * d)) p = σ.perm p := by
  have digits (s : ℕ) (hs : s ≤ r) : route (layer (settings (origins σ))) 0 (d * d * s) p =
      ((List.finRange r).take s).foldl (fun π s => π.trans (σ s).1) (Equiv.refl (Position T r d)) p := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [Nat.mul_succ, route_add, route_digit σ ⟨s, hs⟩, ih (by omega),
        List.take_succ_eq_append_getElem (by simpa using hs), List.foldl_append, List.getElem_finRange]
      rfl
  rw [show route (layer (settings (origins σ))) 0 (r * (d * d)) p = _ from
    congrArg (route _ 0 · p) (mul_comm r (d * d)), digits r le_rfl, List.take_of_length_le (by simp)]
  rfl

/-! ## The circuits -/

variable [Fintype T]

/-- What arrives at a position is chosen among three entries, by two comparisons of keys. -/
theorem hasCirc_exchangeAlong (β : Type) [Bits β] (s : Fin r) (h : ℕ) (p : Position T r d) :
    HasCirc (fun x : (Position T r d → Word d) × (Position T r d → β) => x.2 (exchangeAlong s h x.1 p))
      (12 * d + 6 * len β) := by
  have choice (left here right : Position T r d) : HasCirc (fun x : (Position T r d → Word d) × (Position T r d → β) =>
      if num (x.1 right) < num (x.1 here) then x.2 right
      else if num (x.1 here) < num (x.1 left) then x.2 left else x.2 here) (12 * d + 6 * len β) := by gates
  refine (choice (line s p (Pratt.left h (placeOnLine s p))) (line s p (placeOnLine s p))
    (line s p (Pratt.right h (placeOnLine s p)))).congr fun x => ?_
  simp only [exchangeAlong, Pratt.partner]
  split_ifs <;> rfl

/-- Each layer of the sorting network takes `18 d` gates for each position. -/
theorem hasCirc_keysAfter (s : Fin r) (c : ℕ) : HasCirc (fun keys : Position T r d → Word d => keysAfter s keys c)
    (c * (Fintype.card (Position T r d) * (18 * d))) := by
  have one (h : ℕ) (p : Position T r d) :
      HasCirc (fun keys : Position T r d → Word d => keys (exchangeAlong s h keys p)) (18 * d) :=
    ((hasCirc_exchangeAlong (Word d) s h p).comp_proj (IsProj.id.prodMk .id)).mono (by rw [len_word]; omega)
  induction c with
  | zero => exact IsProj.id.hasCirc
  | succ c ih =>
    exact ((HasCirc.pi_const (one (Pratt.distance d (d * d - (c + 1))))).comp ih).mono (by rw [Nat.succ_mul c]; omega)

/-- The setting takes `18 d³` gates for each position and layer. We can afford to sort afresh for every layer. -/
theorem hasCirc_settings :
    HasCirc (settings (T := T) (r := r) (d := d)) (18 * d ^ 3 * (Fintype.card (Position T r d) * (r * (d * d)))) := by
  have one (l : Fin (r * (d * d))) : HasCirc (fun keys : Fin r → Position T r d → Word d => settings keys l)
      (d * d * (Fintype.card (Position T r d) * (18 * d))) :=
    ((hasCirc_keysAfter (layerDigit l) (d * d - (l % (d * d) + 1))).comp_proj
      (IsProj.apply (δ := fun _ => Position T r d → Word d) (layerDigit l))).mono
      (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  refine (HasCirc.pi_const one).mono (le_of_eq ?_)
  rw [Fintype.card_fin]
  ring

/-- Given the setting, any one bit about where a layer takes `p` costs two comparisons. -/
theorem hasCirc_layer (l : ℕ) (p : Position T r d) (f : Position T r d → F2) :
    HasCirc (fun S : Settings T r d => f (layer S l p)) (12 * d + 6) := by
  unfold layer
  split_ifs with inside
  · exact ((hasCirc_exchangeAlong F2 _ _ p).comp_proj (f := fun S : Settings T r d => (S ⟨l, inside⟩, f))
      (by fun_prop)).mono (by simp)
  · exact (IsProj.const _).hasCirc

end Superlinear.LinearSystems
