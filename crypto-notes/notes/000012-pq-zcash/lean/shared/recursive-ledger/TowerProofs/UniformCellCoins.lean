import TowerProofs.PinFreeCertificates
import TowerProofs.Offsets
import TowerProofs.BuiltConstants
/-! Coins read off a uniform cell (test word, coin words): all Draw hypotheses, and the built levels. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP
attribute [local irreducible] instFintypeQ
theorem pr_and {A B : Type} [Fintype A] [Fintype B] (p : A → Prop) (q : B → Prop) : (pr fun z : A × B => p z.1 ∧ q z.2) = pr p * pr q := by
  unfold pr; rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, ← card_product, ← Fintype.card_prod]; congr; ext; simp
theorem unif_add {A B : Type} [Fintype A] [Fintype B] [AddGroup A] [AddGroup B] (f : A → B) (a : ∀ x y, f (x + y) = f x + f y) (s : Function.Surjective f) (p : B → Prop) :
    pr (fun x => p (f x)) = pr p := by
  have k : ∀ q : B → Prop, (#{x | q (f x)} : ℝ) = #{y | q y} * #{x | f x = 0} := fun q => by
    rw [card_eq_sum_card_fiberwise (f := f) (t := {y | q y}) fun x m => by simpa using m, ← Nat.cast_mul, ← smul_eq_mul, ← sum_const]
    refine congrArg _ (sum_congr rfl fun y m => Eq.trans (congrArg _ ?_) (AddMonoidHom.card_fiber_eq_of_mem_range (AddMonoidHom.mk' f a) (s y) (s 0)))
    ext x; have := (mem_filter.mp m).2; simp only [mem_filter, mem_univ, true_and, AddMonoidHom.mk'_apply]; exact ⟨(·.2), fun e => ⟨e ▸ this, e⟩⟩
  have t := k fun _ => True
  have z : (0 : ℝ) < #{x | f x = 0} := Nat.cast_pos.mpr (card_pos.mpr ((s 0).imp fun x e => by simpa using e))
  simp only [filter_true, card_univ] at t
  rw [pr, pr, k, t, mul_div_mul_right _ _ z.ne']
theorem bit_surj : Function.Surjective fun (x : Q) (i : Fin 128) => x.bit i :=
  ((Fintype.bijective_iff_injective_and_card (α := Q) _).mpr ⟨fun a b e => BitVec.eq_of_getLsbD_eq fun i h => congrFun e ⟨i, h⟩, by rw [card_Q]; simp⟩).2
/-- distinct bits of distinct words are uniform -/
theorem unif_bits {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (f : ι → κ × Fin 128) (i : Function.Injective f) (p : (ι → Bool) → Prop) :
    pr (fun w : κ → Q => p fun x => (w (f x).1).bit (f x).2) = pr p := unif_add (fun (w : κ → Q) x => (w (f x).1).bit (f x).2) (fun _ _ => funext fun _ => Q.bit_add _ _ _) (fun y => by
  obtain ⟨z, rfl⟩ := i.surjective_comp_right y
  choose w hw using fun k => bit_surj fun b => z (k, b)
  exact ⟨w, funext fun x => congrFun (hw _) _⟩) p
structure Coin (Cell : Type) [Fintype Cell] where
  n : ℕ
  tw : Cell → Q
  cw : Cell → Fin n → Q
  unif : ∀ p : Q × (Fin n → Q) → Prop, (pr fun y => p (tw y, cw y)) ≤ pr p
namespace Coin
variable {Cell C ι S : Type} [Fintype Cell] (c : Coin Cell)
def wd (w : Fin c.n → Q) (i : ℕ) : Q := if h : i < c.n then w ⟨i, h⟩ else 0
/-- g zero bits, then a function of the coin words -/
def rd (g : ℕ) (π : (ℕ → Q) → C) (y : Cell) : Option C := if ∀ i < g, (c.tw y).bit i = false then some (π (c.wd (c.cw y))) else none
theorem draw [Fintype C] [Fintype ι] [DecidableEq ι] {g δ ε} {π : (ℕ → Q) → C} (f : ι → ℕ) (e : (ι → Q) ≃ C) (h : ∀ w, π w = e fun i => w (f i)) (i : Function.Injective f) (l : ∀ i, f i < c.n)
    (g1 : g ≤ 128) (d0 : 0 ≤ δ) (d : δ ≤ 2 ^ g * ε) : Draw ε δ (c.rd g π) := fun p hp => by
  have t : (pr fun x : Q => ∀ i < g, x.bit i = false) ≤ 1 / 2 ^ g := by
    have := unif_bits (fun i : Fin g => ((), i.castLE g1)) (fun a b e => Fin.castLE_injective g1 (congrArg Prod.snd e)) (· = fun _ => false)
    rw [← pr_equiv (Equiv.funUnique Unit Q)]
    refine (pr_mono fun w e => funext fun i => e i i.2).trans (this.le.trans ((@pr_card _ _ _ (fun _ => propDecidable _) 1 (Nat.cast_le_one.mpr (card_le_one.mpr fun a x b y => by simp only [mem_filter] at x y; exact x.2.trans y.2.symm))).trans (by simp)))
  have u := unif_add (fun (w : Fin c.n → Q) i => w ⟨f i, l i⟩) (fun _ _ => rfl) (Function.Injective.surjective_comp_right fun a b e => i (congrArg Fin.val e)) fun v => p (e v)
  replace u := u.trans (pr_equiv e p)
  refine (pr_mono (q := fun y => (∀ i < g, (c.tw y).bit i = false) ∧ p (e fun i => c.cw y ⟨f i, l i⟩)) fun y ⟨x, a, b⟩ => ?_).trans ((c.unif fun z => (∀ i < g, z.1.bit i = false) ∧ p (e fun i => z.2 ⟨f i, l i⟩)).trans ?_)
  · unfold rd at a; split_ifs at a with k; cases a
    exact ⟨k, by simpa only [h, wd, l, dif_pos] using b⟩
  · exact le_trans (pr_and (fun x : Q => ∀ i < g, x.bit i = false) fun w : Fin c.n → Q => p (e fun i => w ⟨f i, l i⟩)).le ((mul_le_mul t (u.le.trans (hp.trans d)) (pr_nonneg _) (by positivity)).trans (le_of_eq (by field_simp)))
theorem draw2 {a b g δ ε} (f f' : ℕ → ℕ) (i : Function.Injective (Sum.elim (fun i : Fin a => f i) fun j : Fin b => f' j)) (l : (∀ i < a, f i < c.n) ∧ ∀ i < b, f' i < c.n)
    (g1 : g ≤ 128) (d0 : 0 ≤ δ) (d : δ ≤ 2 ^ g * ε) : Draw ε δ (c.rd g fun w => ((fun i : Fin a => w (f i)), fun j : Fin b => w (f' j))) :=
  c.draw _ (Equiv.sumArrowEquivProdArrow _ _ _) (fun _ => rfl) i (fun x => by cases x; exacts [l.1 _ (Fin.is_lt _), l.2 _ (Fin.is_lt _)]) g1 d0 d
theorem dd (g X : ℕ) {a : ℝ} (h : a ≤ 2 ^ g) : a / Fintype.card Q ≤ 2 ^ (g + X) * (1 / 2 ^ (128 + X)) := by
  rw [card_Q, pow_add, pow_add]; push_cast; rw [div_le_iff₀ (by positivity)]; refine h.trans (le_of_eq ?_); field_simp; norm_num
def src (X : ℕ) : Src Q Cell := ⟨fun g => c.rd (g + X) (· 0), fun g n => c.rd (g + X) fun w i => w (if g = 1 then n - 1 - i else i)⟩
theorem one {g δ ε} (n : 0 < c.n) (g1 : g ≤ 128) (d0 : 0 ≤ δ) (d : δ ≤ 2 ^ g * ε) : Draw ε δ (c.rd g (· 0)) :=
  c.draw (fun _ : Unit => 0) (Equiv.funUnique _ _) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => n) g1 d0 d
theorem src_ok {X} (x : X ≤ 12) (n : 64 ≤ c.n) : (c.src X).OK (1 / 2 ^ (128 + X)) := by
  refine ⟨by positivity, fun g l => ⟨?_, fun m k => ?_⟩⟩ <;> dsimp only [src]
  · exact c.one (by omega) (by omega) (by positivity) (dd g X le_rfl)
  · have := c.draw (g := g + X) (π := fun w (i : Fin m) => w (if g = 1 then m - 1 - i else i)) (fun i : Fin m => if g = 1 then m - 1 - i else i) (Equiv.refl _) (fun _ => rfl)
      (fun a b e => Fin.ext (by dsimp only at e; split_ifs at e <;> omega)) (fun i => by split_ifs <;> omega) (by omega) (by positivity) (dd g X le_rfl)
    convert this
end Coin
/-- positions: group g (a set bit of t), stratum j, free bits from the 32-bit field number off + j -/
def pos (dp g j : ℕ) (b : ℕ → Bool) : Fin (2 ^ dp) := .ofNat _ (Nat.ofBits (fun i : Fin (dp - g) => b i) + 2 ^ (dp - g) * j)
def psQ (t dp : ℕ) (w : Fin ((t + 3) / 4) → Q) : List (Fin (2 ^ dp)) := (List.range 11).reverse.flatMap fun g => if t.testBit g then (List.range (2 ^ g)).map fun j =>
  pos dp g j fun b => if h : (off t g + j) / 4 < (t + 3) / 4 then (w ⟨_, h⟩).bit (32 * ((off t g + j) % 4) + b) else false else []
theorem psQ_len {t dp} (h : t < 2048) (w) : (psQ t dp w).length ≤ t := by
  simp only [psQ, List.length_flatMap, apply_ite List.length, List.length_map, List.length_range, List.length_nil, (off_ok t h).1, le_refl]
theorem psQ_pr {t dp} (h : t < 2048) (d : 10 ≤ dp ∧ dp ≤ 32) (a) (ha : 1 < a) (I : Finset (Fin (2 ^ dp))) (hI : #I < a) :
    (pr fun w => ∀ x ∈ psQ t dp w, x ∈ I) ≤ ((a - 1 : ℕ) / (2 ^ dp : ℕ)) ^ t := by
  have o := (off_ok t h).2
  have e : ∀ g : {g : Fin 11 // t.testBit g}, 2 ^ g.1.1 * 2 ^ (dp - g.1) = 2 ^ dp := fun g => by rw [← pow_add]; congr; omega
  have := q_strata ha _ _ e (by positivity) (fun g x => (finProdFinEquiv x).cast (e g)) (fun g => (Fin.cast_injective _).comp finProdFinEquiv.injective) I hI
  rw [← sum_subtype {g : Fin 11 | t.testBit g} (by simp) fun g => 2 ^ g.1, sum_filter, o.1] at this
  let E : ((Σ g : {g : Fin 11 // t.testBit g}, Fin (2 ^ g.1.1) × Fin (dp - g.1)) → Bool) → ∀ g : {g : Fin 11 // t.testBit g}, Fin (2 ^ g.1.1) → Fin (2 ^ (dp - g.1)) :=
    fun b g j => ⟨Nat.ofBits fun i => b ⟨g, j, i⟩, Nat.ofBits_lt_two_pow _⟩
  have bi : Function.Bijective E := ⟨fun x y z => funext fun ⟨g, j, i⟩ => by
    simpa [E] using congrArg (fun v => (v g j).1.testBit i) z, fun v => ⟨fun x => (v x.1 x.2.1).1.testBit x.2.2, funext fun g => funext fun j => Fin.ext
      ((Nat.ofBits_testBit _ _).trans (Nat.mod_eq_of_lt (v g j).2))⟩⟩
  have l : ∀ (g : {g : Fin 11 // t.testBit g}) (j : Fin (2 ^ g.1.1)), (off t g.1 + j) / 4 < (t + 3) / 4 := fun g j => by have := (o.2 g.1 g.1.2 g.2).1; omega
  rw [← pr_equiv (Equiv.ofBijective E bi), ← unif_bits (fun x => ((⟨_, l x.1 x.2.1⟩ : Fin ((t + 3) / 4)), ⟨32 * ((off t x.1.1 + x.2.1) % 4) + x.2.2, by omega⟩))] at this
  · refine (pr_mono fun w z g j => ?_).trans this
    convert z _ (List.mem_flatMap.mpr ⟨g.1, by simp, by rw [if_pos g.2]; exact List.mem_map.mpr ⟨j, by simp, rfl⟩⟩) using 1
    refine Fin.ext (Eq.trans (Nat.mod_eq_of_lt (Fin.is_lt _)).symm ?_)
    simp only [pos, l, dif_pos]; rfl
  · rintro ⟨g, j, i⟩ ⟨g', j', i'⟩ z
    simp only [Prod.mk.injEq, Fin.mk.injEq] at z
    obtain rfl : g = g' := Subtype.ext (Fin.ext (by
      by_contra n
      rcases lt_or_gt_of_ne n with n | n
      · have := (o.2 _ g'.1.2 g'.2).2 _ n; omega
      · have := (o.2 _ g.1.2 g.2).2 _ n; omega))
    congr <;> omega
end TowerProofs
