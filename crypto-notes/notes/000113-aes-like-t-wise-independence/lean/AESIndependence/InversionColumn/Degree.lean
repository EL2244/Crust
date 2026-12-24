import Mathlib

/-!
# Functions of low algebraic degree

The algebraic degree of a function on bits is measured by its derivatives: each derivative lowers it by one. The fact
that we need is that a function sums to zero if its degree is less than the number of bits. So the affine weights
`α y + β`, about which the count of zeros says nothing, annihilate every quadratic function.
-/

namespace AESIndependence.InversionColumn

variable {U V W W' F : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup W'] [Field F] {k : ℕ}

/-- The algebraic degree of `g` is less than `k`: all its derivatives of order `k` vanish. -/
def DegreeLT : ℕ → (V → W) → Prop
  | 0, g => ∀ x, g x = 0
  | k + 1, g => ∀ u, DegreeLT k (fwdDiff u g)

namespace DegreeLT

variable {g h : V → W}

theorem congr (hg : DegreeLT k g) (eq : ∀ x, g x = h x) : DegreeLT k h := funext eq ▸ hg

theorem zero : DegreeLT k fun _ : V => (0 : W) := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih => exact fun _ => ih.congr fun _ => (sub_self 0).symm

theorem const (w : W) : DegreeLT (k + 1) fun _ : V => w := fun _ => zero.congr fun _ => (sub_self w).symm

theorem linear (L : V →+ W) : DegreeLT (k + 2) L := fun u => (const (L u)).congr fun x => by simp [fwdDiff]

theorem add (hg : DegreeLT k g) (hh : DegreeLT k h) : DegreeLT k fun x => g x + h x := by
  induction k generalizing g h with
  | zero => exact fun x => by simp [hg x, hh x]
  | succ k ih => exact fun u => (ih (hg u) (hh u)).congr fun x => sub_add_sub_comm _ _ _ _

theorem map (hg : DegreeLT k g) (L : W →+ W') : DegreeLT k fun x => L (g x) := by
  induction k generalizing g with
  | zero => exact fun x => by simp [hg x]
  | succ k ih => exact fun u => (ih (hg u)).congr fun x => map_sub L _ _

theorem comp (hg : DegreeLT k g) (L : U →+ V) (d : V) : DegreeLT k fun x => g (L x + d) := by
  induction k generalizing g with
  | zero => exact fun x => hg _
  | succ k ih => exact fun u => (ih (hg (L u))).congr fun x => by simp only [fwdDiff, map_add, add_right_comm _ d]

theorem id_mul {g : F → F} (hg : DegreeLT k g) : DegreeLT (k + 1) fun x => x * g x := by
  induction k generalizing g with
  | zero => exact fun u x => by simp [fwdDiff, hg _]
  | succ k ih =>
    refine fun u => ((ih (hg u)).add ((hg.comp (.id F) u).map (.mulLeft u))).congr fun x => ?_
    show x * (g (x + u) - g x) + u * g (x + u) = (x + u) * g (x + u) - x * g x
    ring

/-- In characteristic two, squaring is linear and cubing is quadratic. -/
theorem cube [CharP F 2] : DegreeLT 3 fun x : F => x ^ 3 :=
  (linear (k := 0) (frobenius F 2).toAddMonoidHom).id_mul.congr fun x => (pow_succ' x 2).symm

variable [CharP F 2]

private theorem sum_bits {n : ℕ} {g : (Fin n → ZMod 2) → F} (hg : DegreeLT k g) (hn : k ≤ n) : ∑ x, g x = 0 := by
  induction k generalizing n with
  | zero => exact Finset.sum_eq_zero fun x _ => hg x
  | succ k ih =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have cons_add (b c : ZMod 2) (x y : Fin n → ZMod 2) :
        (Fin.cons b x + Fin.cons c y : Fin (n + 1) → ZMod 2) = Fin.cons (b + c) (x + y) :=
      funext (Fin.cases (by simp) (by simp))
    let L : (Fin n → ZMod 2) →+ Fin (n + 1) → ZMod 2 := .mk' (Fin.cons 0 ·) fun x y => (cons_add 0 0 x y).symm
    rw [← ih ((hg (Fin.cons 1 0)).comp L 0) (by omega), ← (Fin.consEquiv fun _ => ZMod 2).sum_comp,
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => (Fin.sum_univ_two _).trans ?_
    show g (Fin.cons 0 x) + g (Fin.cons 1 x) = g (Fin.cons 0 x + 0 + Fin.cons 1 0) - g (Fin.cons 0 x + 0)
    rw [add_zero, cons_add, zero_add, add_zero, CharTwo.sub_eq_add, add_comm]

theorem sum_eq_zero [Fintype F] {g : F → F} (hg : DegreeLT k g) (hk : 2 ^ k ≤ Fintype.card F) : ∑ x, g x = 0 := by
  let _ := ZMod.algebra F 2
  let bits := (Module.finBasis (ZMod 2) F).equivFun.symm
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Nat.pow_le_pow_iff_right one_lt_two] at hk
  rw [← bits.toEquiv.sum_comp]
  exact sum_bits ((hg.comp bits.toAddMonoidHom 0).congr fun x => congrArg g (add_zero _)) hk

end DegreeLT

variable (V W) in
/-- The quadratic functions: those of algebraic degree at most two. -/
def quadratic : AddSubgroup (V → W) where
  carrier := {g | DegreeLT 3 g}
  zero_mem' := DegreeLT.zero
  add_mem' := DegreeLT.add
  neg_mem' hg := DegreeLT.map hg negAddMonoidHom

theorem mem_quadratic {g : V → W} : g ∈ quadratic V W ↔ DegreeLT 3 g := Iff.rfl

end AESIndependence.InversionColumn
