import NoisyXor.Circular.Reading
import Shared.Cryptography.ExtraGates.Indist

/-! # Encrypting the labels that a key selects, under that key (Lemma 10.2)

The positions of a block form a cube. Each edge of the cube has a hidden bit, the sum of the key bits at its two ends. To
encrypt labels, we add them to the key as a table and publish samples under the result.

An equation that contains `x v'`, presented as if it contained `x v`, is a noisy encryption of `x v + x v'`. So adding a
selected label at both ends of an edge just adds a known bit, and swaps the two ends or not. Anyone can do this to given
samples, and hence the encryption looks uniform.

The paper arranges the positions in a cycle and sorts the samples. The parallel edges of a cube are disjoint, so here the
swaps form a permutation and nothing has to be sorted. The hidden bits determine each block only up to its complement,
which flips all true values alike. The paper publishes the missing bits. We cancel the flip with an encryption of zero. -/

noncomputable section
namespace NoisyXor.Circular
open Complexity Cryptography Function

/-- A block, a direction and one end of an edge. -/
abbrev Edge (H : Type) (u : ℕ) : Type := H × Fin u × Str u

/-- One table holds a bit of the labels of all edges in one direction. It is given by the block, the direction, the end by
which the edges are named, the bit of the labels, and a factor: 1 for the table itself and 0 for the encryption of zero.
-/
abbrev Slot (H : Type) (u : ℕ) (S : Type) : Type := H × Fin u × F2 × S × F2

/-- `R` groups of `B` samples for each table. -/
abbrev Ciphertext (H : Type) (u : ℕ) (S : Type) (R B : ℕ) : Type := Slot H u S × Fin R × Fin B → Sample H u

variable {G : GateSet} {H S : Type} {u R B c q m s M : ℕ} {μ ε : ℝ}

/-! ## The hidden bits -/

def differences (x : Key H u) (e : Edge H u) : F2 := x e.1 (update e.2.2 e.2.1 0) + x e.1 (update e.2.2 e.2.1 1)

/-- The point after `i` steps of the walk from 0 to `v`. -/
def walk (v : Str u) (i : ℕ) : Str u := fun j => if j.val < i then v j else 0

/-- The key with the hidden bits `c` that vanishes at the position 0 of every block. -/
def rebuild (c : Edge H u → F2) : Key H u := fun h v => ∑ i, v i * c (h, i, walk v i)

theorem apply_update_eq (x : Key H u) (h : H) (i : Fin u) (v : Str u) (t : F2) :
    x h (update v i t) = x h (update v i 0) + differences x (h, i, v) * t :=
  F2.apply_eq (fun t => x h (update v i t)) t

theorem rebuild_differences (x : Key H u) (h : H) (v : Str u) : rebuild (differences x) h v = x h v - x h 0 := by
  have step (i : Fin u) : v i * differences x (h, i, walk v i) = x h (walk v (i + 1)) - x h (walk v i) := by
    have before : update (walk v i) i 0 = walk v i := funext fun j => by grind [walk, update_apply]
    have after : update (walk v i) i (v i) = walk v (i + 1) := funext fun j => by grind [walk, update_apply]
    rw [← after, apply_update_eq x, before]
    ring
  simp only [rebuild, step]
  rw [← Finset.sum_range fun i => x h (walk v (i + 1)) - x h (walk v i), Finset.sum_range_sub fun i => x h (walk v i),
    show walk v u = v from funext fun j => ite_eq_left j.2]
  rfl

/-! ## The cipher -/

variable [Fintype H] [DecidableEq H] [Fintype S]

/-- The key `x` plus one table of the labels `ℓ`. -/
def withTable (x : Key H u) (ℓ : Edge H u → S → F2) : Slot H u S → Key H u
  | (h, i, side, l, factor) => fun h' v => x h' v + (if h' = h then factor else 0) * ℓ (h', i, update v i side) l

def encrypt (μ : ℝ) (R B : ℕ) (x : Key H u) (ℓ : Edge H u → S → F2) : Law (Ciphertext H u S R B) :=
  Law.pi fun j => paritySample μ (withTable x ℓ j.1)

/-- Decryption needs only the hidden bits. -/
def decrypt (p : Ciphertext H u S R B × (Edge H u → F2)) (e : Edge H u) (l : S) : F2 :=
  ∑ factor, readEntry (rebuild p.2) e.1 e.2.2 fun r b => p.1 ((e.1, e.2.1, e.2.2 e.2.1, l, factor), r, b)

theorem encrypt_map_slot (x : Key H u) (ℓ : Edge H u → S → F2) (slot : Slot H u S) :
    ((encrypt μ R B x ℓ).map fun ct r b => ct (slot, r, b)) =
      ((paritySample μ (withTable x ℓ slot)).iid (Fin B)).iid (Fin R) :=
  congrArg (Law.map · curry) <|
    (Law.pi_map_comp (fun j : Slot H u S × Fin R × Fin B => paritySample μ (withTable x ℓ j.1))
      (e := Prod.mk slot) fun _ _ h => congrArg Prod.snd h).trans (Law.pi_uncurry _)

theorem decrypt_is_right (reliable : Reliable μ c) (x : Key H u) (ℓ : Edge H u → S → F2) :
    ((encrypt μ (c * q) (2 ^ u * c) x ℓ).pr fun ct => decrypt (ct, differences x) ≠ ℓ)
      ≤ Fintype.card (Edge H u × S × F2) * (1 / 2 ^ q) := by
  let misread (j : Edge H u × S × F2) (ct : Ciphertext H u S (c * q) (2 ^ u * c)) : Prop :=
    (readEntry (rebuild (differences x)) j.1.1 j.1.2.2 fun r b => ct ((j.1.1, j.1.2.1, j.1.2.2 j.1.2.1, j.2), r, b))
      ≠ j.2.2 * ℓ j.1 j.2.1 - ∑ h, x h 0
  refine le_trans (Law.pr_mono _ fun ct wrong => ?_) (Law.pr_exists_le_card_mul_const (E := misread) _ ?_)
  · by_contra none
    refine wrong (funext₂ fun e l => ?_)
    rw [decrypt, Finset.sum_congr rfl fun factor _ => not_not.1 (not_exists.1 none (e, l, factor)), F2.sum_univ]
    linear_combination -LinearBits.add_self (∑ h, x h 0)
  · rintro ⟨⟨h, i, v⟩, l, factor⟩
    have right := readEntry_is_right (q := q) (x := rebuild (differences x)) (x' := withTable x ℓ (h, i, v i, l, factor))
      (h := h) (v := v) (entry := factor * ℓ (h, i, v) l - ∑ h, x h 0) reliable fun a at_v => by
      simp only [withTable, rebuild_differences, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, at_v, update_eq_self]
      linear_combination LinearBits.add_self (∑ h, x h (a h))
    rwa [← encrypt_map_slot] at right

/-! ## Security -/

/-- Samples under `x` can be rewritten as samples under a key that has been permuted and shifted in a known way. -/
theorem exists_rewriting {swap : H → Str u → Str u} (involutive : ∀ h, Involutive (swap h)) (known : Key H u) :
    ∃ f : Sample H u → Sample H u, Bijective f ∧
      ∀ x : Key H u, (paritySample μ x).map f = paritySample μ fun h v => x h (swap h v) + known h v := by
  let move (a : H → Str u) (h : H) := swap h (a h)
  have twice : Involutive move := fun a => funext fun h => involutive h (a h)
  refine ⟨fun p => (move p.1, p.2 + ∑ h, known h (move p.1 h)), Finite.injective_iff_bijective.1 ?_, fun x => ?_⟩
  · rintro ⟨a, y⟩ ⟨a', y'⟩ same
    obtain rfl : a = a' := twice.injective (congrArg Prod.fst same)
    exact congrArg _ (add_right_cancel (congrArg Prod.snd same))
  · conv_rhs => rw [paritySample, ← law_bijective twice.bijective]
    simp only [paritySample, law_bind, Law.bind_map, Law.map_map]
    refine Law.bind_congr _ fun a => Law.map_congr (bernoulliBit μ) fun e => congrArg (Prod.mk (move a)) ?_
    simp only [move, involutive _ _, Finset.sum_add_distrib]
    ring

/-- Adding a table of selected labels to the key swaps the ends of some edges, and adds known bits. -/
theorem withTable_selected (Y : Edge H u → F2 → S → F2) (slot : Slot H u S) :
    ∃ (swap : H → Str u → Str u) (known : Key H u), (∀ h, Involutive (swap h)) ∧
      ∀ x, withTable x (fun e => Y e (differences x e)) slot = fun h v => x h (swap h v) + known h v := by
  obtain ⟨block, i, side, l, factor⟩ := slot
  let entry (h : H) (v : Str u) (b : F2) := (if h = block then factor else 0) * Y (h, i, update v i side) b l
  refine ⟨fun h v => update v i (v i + (entry h v 0 + entry h v 1)), fun h v => entry h v 0, fun h v => ?_,
    fun x => funext₂ fun h v => ?_⟩
  · simp only [entry, update_idem, update_self, LinearBits.add_add_cancel_right, update_eq_self]
  · have same : differences x (h, i, update v i side) = differences x (h, i, v) := by simp only [differences, update_idem]
    have here := apply_update_eq x h i v (v i)
    rw [update_eq_self] at here
    change x h v + entry h v (differences x (h, i, update v i side)) = _
    rw [same, F2.apply_eq (entry h v), apply_update_eq x, here]
    ring

/-- To an observer who knows both strings of every edge, the encryption of the selected ones looks uniform. -/
theorem hides_selected_labels (fits : Fits H u M) (few : Fintype.card (Slot H u S × Fin R × Fin B) ≤ m)
    (hard : paritySamples H μ u m ≈[G; s + m * M ^ 4, ε] unif _) (Y : Edge H u → F2 → S → F2) :
    ((unif (Key H u)).bind fun x => encrypt μ R B x fun e => Y e (differences x e)) ≈[G; s, ε] unif _ := by
  obtain ⟨pick⟩ : Nonempty (Slot H u S × Fin R × Fin B ↪ Fin m) :=
    Embedding.nonempty_of_card_le (few.trans (Fintype.card_fin m).ge)
  choose swap known involutive key using withTable_selected Y
  choose f bijective rewrites using fun slot => exists_rewriting (μ := μ) (involutive slot) (known slot)
  let simulate (v : Fin m → Sample H u) : Ciphertext H u S R B := fun j => f j.1 (v (pick j))
  have simulated (ν : Law (Sample H u)) : (ν.iid (Fin m)).map simulate = Law.pi fun j => ν.map (f j.1) := by
    rw [Law.pi_map (fun _ => ν) fun j : Slot H u S × Fin R × Fin B => f j.1, ← Law.pi_map_comp (fun _ => ν) pick.injective]
    rfl
  have real : (paritySamples H μ u m).map simulate =
      (unif (Key H u)).bind fun x => encrypt μ R B x fun e => Y e (differences x e) := by
    simp only [paritySamples, Law.bind_map, simulated, rewrites, encrypt, key]
  have ideal : (unif _).map simulate = unif _ := by
    rw [unif_fun (Fin m), simulated, unif_fun (Slot H u S × Fin R × Fin B)]
    exact congrArg Law.pi (funext fun j => law_bijective (bijective j.1))
  have table (slot : Slot H u S) : HasCirc (f slot) (M ^ 4) := (HasCirc.table _).mono <| by
    have ⟨two, _, _, _, _⟩ := fits
    rw [← Nat.card_eq_fintype_card]
    monomial_bound two
  rw [← real, ← ideal]
  exact hard.map (HasCirc.pi_const fun j => (table j.1).comp_proj (IsProj.apply (δ := fun _ => Sample H u) (pick j)))
    (by gcongr)

/-! ## The size of decryption -/

theorem hasCirc_rebuild (fits : Fits H u M) : HasCirc (rebuild (H := H) (u := u)) (M ^ 3) := by
  refine (HasCirc.pi_const fun h => .pi_const fun v => .sum (s := 0) Finset.univ fun i _ =>
    ((IsProj.apply (δ := fun _ : Edge H u => F2) (h, i, walk v i)).const_mul (v i)).hasCirc).mono ?_
  have ⟨two, _, _, _, _⟩ := fits
  have := fits.address
  simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, len_F2]
  monomial_bound two

theorem hasCirc_decrypt (fits : Fits H u M) (hR : R ≤ M) (hB : B ≤ M) (e : Edge H u) (l : S) :
    HasCirc (fun p : Ciphertext H u S R B × _ => decrypt p e l) (M ^ 16) := by
  refine (HasCirc.sum Finset.univ fun factor _ =>
    (hasCirc_readEntry fits hR hB e.1 e.2.2).comp₂ (φ := fun x => readEntry x e.1 e.2.2)
      ((hasCirc_rebuild fits).comp_proj IsProj.id.snd) (IsProj.hasCirc (s := 0)
        (f := fun (p : Ciphertext H u S R B × (Edge H u → F2)) r b => p.1 ((e.1, e.2.1, e.2.2 e.2.1, l, factor), r, b))
        (by fun_prop))).mono ?_
  simp only [Finset.card_univ, ZMod.card, len_F2]
  monomial_bound fits.two

end NoisyXor.Circular
