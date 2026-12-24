import ShannonKEM.GeneralForm.Transform
import ShannonKEM.Specification.EncryptionCircuit.PositionsFromRanks
import ShannonKEM.Specification.Sampler.NearlyUniformVectors
/-! This file defines circuits arranged in layers and counts the gates needed to add two numbers and
to multiply by a constant. Its main result, `spotted`, bounds the gates and layers needed to compute
the positions of the ones in the sender's secret vectors from the bits that the sampler reads. -/
noncomputable section
namespace ShannonKEM.Gates
open Classical Sum Counting
variable {X : Type} {W V T U : Wires X} {c c' d d' L N a t l n : ℕ}
/-- `Ply c d W T` says that the wires `T` can be computed from the wires `W` with at most `c` gates
in at most `d` layers. -/
inductive Ply {X : Type} : ℕ → ℕ → Wires X → Wires X → Prop
  | done {c d : ℕ} {W T : Wires X} : (∀ g, T g → Has W g) → Ply c d W T
  | tier {c c' d : ℕ} {W T : Wires X} (ι : Type) [Fintype ι] (op : ι → Bit → Bit → Bit) (a b : X → ι → Bit) : HasV W a → HasV W b → Nat.card ι + c ≤ c' →
      Ply c d (both W (vec fun x i => op i (a x i) (b x i))) T → Ply c' (d + 1) W T
theorem Ply.le (p : Ply c d W T) : ∀ {c' d'}, c ≤ c' → d ≤ d' → Ply c' d' W T := by
  induction p with
  | done k => exact fun _ _ => .done k
  | tier ι op a b x y z _ ih =>
    intro c' d' u v
    obtain ⟨d', rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by omega⟩
    exact .tier ι op a b x y (Nat.le_trans z u) (ih (Nat.le_refl _) (by omega))
theorem Ply.mono (p : Ply c d W T) : ∀ {V : Wires X}, (∀ g, W g → Has V g) → Ply c d V T := by
  induction p with
  | done k => exact fun s => .done fun g q => (k g q).up s
  | tier ι op a b x y z _ ih => exact fun s => .tier ι op a b (fun i => (x i).up s) (fun i => (y i).up s) z (ih fun g q => q.elim (fun q => (s g q).old) .new)
/-- For two circuits in sequence, the gates add up, and so do the layers. -/
theorem Ply.bind (p : Ply c d W T) : (∀ V : Wires X, (∀ {g}, Has W g → Has V g) → (∀ g, T g → Has V g) → Ply c' d' V U) → Ply (c + c') (d + d') W U := by
  induction p with
  | done k => exact fun q => (q _ id k).le (Nat.le_add_left ..) (Nat.le_add_left ..)
  | tier ι op a b x y z _ ih => exact fun q => (Ply.tier ι op a b x y (Nat.le_refl _) (ih fun V u s => q V (fun h => u h.old) s)).le (by omega) (by omega)
/-- Two circuits side by side share their layers. -/
theorem Ply.both : ∀ {d c c' : ℕ} {W : Wires X}, Ply c d W T → Ply c' d W U → Ply (c + c') d W (both T U) := by
  intro d
  induction d with
  | zero => intro c c' W p q; cases p with | done k => cases q with | done k' => exact .done fun g z => z.elim (k g) (k' g)
  | succ d ih =>
    intro c c' W p q
    cases p with
    | done k => exact (q.bind (c' := 0) (d' := 0) fun V u s => .done fun g z => z.elim (fun z => u (k g z)) (s g)).le (by omega) (by omega)
    | tier ι op a b x y z p =>
      cases q with
      | done k => exact ((Ply.tier ι op a b x y z p).bind (c' := 0) (d' := 0) fun V u s => .done fun g z => z.elim (s g) fun z => u (k g z)).le (by omega) (by omega)
      | tier κ op' a' b' x' y' z' q =>
        exact .tier (ι ⊕ κ) (Sum.elim op op') (fun x => Sum.elim (a x) (a' x)) (fun x => Sum.elim (b x) (b' x)) (fun | inl i => x i | inr i => x' i) (fun | inl i => y i | inr i => y' i) (by rw [Nat.card_sum]; omega)
          (ih (p.mono fun g h => h.elim (fun h => .inl (.inl h)) fun ⟨i, e⟩ => .new ⟨inl i, e⟩) (q.mono fun g h => h.elim (fun h => .inl (.inl h)) fun ⟨i, e⟩ => .new ⟨inr i, e⟩))
/-- So do any number of circuits. -/
theorem Ply.all (f : ℕ → ℕ) (T : ℕ → Wires X) : ∀ n, (∀ i, i < n → Ply (f i) d W (T i)) → Ply (∑ i ∈ Finset.range n, f i) d W fun g => ∃ i, i < n ∧ T i g
  | 0, _ => .done fun _ ⟨_, q, _⟩ => absurd q (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [Finset.sum_range_succ]
    exact ((Ply.all f T n fun i q => h i (by omega)).both (h n (by omega))).bind (c' := 0) (d' := 0) fun _ _ s => .done fun g ⟨i, q, z⟩ =>
      s g ((Nat.lt_or_ge i n).imp (fun q => ⟨i, q, z⟩) fun y => by rwa [show i = n by omega] at z)
/-- A circuit of `n` gates has at most `n` layers. -/
theorem Ply.of (p : Cost n W T) : Ply n n W T := by
  induction p with
  | done k => exact .done k
  | gate op g h x y _ ih => exact .tier (Fin 1) (fun _ => op) (fun x _ => g x) (fun x _ => h x) (fun _ => x) (fun _ => y) (by rw [Nat.card_fin]; omega) (ih.mono fun w q => q.elim (fun q => .inl (.inl q)) fun q => .new ⟨0, q⟩)
theorem Ply.cost (p : Ply c d W T) : Cost c W T := by
  induction p with
  | done k => exact .done k
  | tier ι op a b x y z _ ih => exact ((Cost.vec fun i => (x i).op (op i) (y i)).next ih).le (by omega)
/-- The lowest `L` bits of the sum of two numbers and a carry bit can be computed with five gates
per bit. -/
theorem add5 (L : ℕ) : ∀ (a b : X → ℕ) (p : X → Prop) (W : Wires X), Num L W a → Num L W b → (Has W fun x => bit (p x)) →
    Cost (L * 5) W (vec (bnum L fun x => a x + b x + if p x then 1 else 0)) := by
  induction L with
  | zero => exact fun _ _ _ _ _ _ _ => .done fun _ ⟨i, _⟩ => i.elim0
  | succ L ih =>
    intro a b p W ha hb hp
    refine (Cost.bind (m := 1 + (3 + L * 5)) (B1.op Iff ha.low hb.low) fun V u s => ?_).le (by omega)
    have ha : Num (L + 1) V a := fun i => u (ha i)
    have hb : Num (L + 1) V b := fun i => u (hb i)
    have c0 : B1 0 V fun x => a x % 2 = 1 ↔ b x % 2 = 1 := (s _ rfl).c1
    have c1 := B1.op Iff c0 ((u hp).c1 (n := 0))
    have c2 := B1.op Or (B1.op And ha.low hb.low) (B1.op (fun y z => ¬ y ∧ z) c0 ((u hp).c1 (n := 0)))
    refine (Cost.both c1 (Cost.next c2 (ih _ _ _ _ ha.half hb.half (.new rfl)))).out fun g ⟨i, e⟩ => .inl (e ▸ ?_)
    rcases i with ⟨_ | i, hi⟩
    · refine .inl (funext fun x => bit_congr ?_)
      simp only [Nat.testBit_zero, decide_eq_true_eq]; by_cases h : p x <;> simp only [h, ite_true, ite_false, iff_true, iff_false] <;> omega
    · refine .inr ⟨⟨i, by omega⟩, funext fun x => bit_congr ?_⟩
      rw [Nat.testBit_succ]; refine iff_of_eq (congrArg (fun n : ℕ => n.testBit i = true) ?_)
      by_cases h : p x <;> simp only [h, ite_true, ite_false, and_true, and_false, or_false] <;> split <;> omega
theorem Num.cast {a b : X → ℕ} (h : Num L W a) (e : ∀ x, a x = b x) : Num L W b := funext e ▸ h
/-- Appending a lowest bit to a number only renames wires. -/
theorem twofold {a : X → ℕ} {b : X → Bit} (h : Num L W a) (k : Has W b) : Num L W fun x => (b x).val + 2 * a x := fun ⟨i, q⟩ => by
  cases i with
  | zero => exact cast (congrArg _ (funext fun x => by rcases F01 (b x) with e | e <;> simp [bnum, bit, e, ZMod.val_one_eq_one_mod])) k
  | succ i => exact cast (congrArg _ (funext fun x => bit_congr (by have := (b x).val_lt; rw [Nat.testBit_succ, show ((b x).val + 2 * a x) / 2 = a x by omega]))) (h ⟨i, by omega⟩)
/-- The number that some wires write needs no gates. -/
theorem has_num : ∀ (n : ℕ) (z : X → ℕ → Bit), HasV W z → Num L W fun x => toNumber (z x) n
  | 0, _, _ => fun i => .const (bit ((0 : ℕ).testBit i = true))
  | n + 1, z, h => Num.cast (twofold (has_num n (fun x i => z x (i + 1)) fun _ => h _) (h 0))
    fun x => (toNumber_succ (z x) n).symm
/-- `sums f c` is the number of additions used to multiply by a constant `c < 2 ^ f`. -/
def sums : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, c => if c ≤ 1 then 0 else sums f (c / 2) + c % 2
/-- The lowest `L` bits of a product with a constant, by doubling and adding. -/
theorem times {y : X → ℕ} (h : Num L W y) : ∀ f c, c < 2 ^ f → Cost (sums f c * (L * 5)) W (vec (bnum L fun x => y x * c))
  | 0, c, q => by
    obtain rfl : c = 0 := by omega
    exact .done (HasV.vec fun i => .const (bit ((0 : ℕ).testBit i = true)))
  | f + 1, c, q => by
    rw [sums]; split
    · rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
      · exact .done (HasV.vec fun i => .const (bit ((0 : ℕ).testBit i = true)))
      · exact .done (HasV.vec (Num.cast h fun x => (Nat.mul_one _).symm))
    rw [Nat.add_mul]
    refine (times h f (c / 2) (by omega)).bind fun V u s => ?_
    have two := twofold (hasV s) (Has.const (W := V) 0)
    have e (x) : y x * c = 2 * (y x * (c / 2)) + y x * (c % 2) := by rw [Nat.mul_left_comm, ← Nat.mul_add, Nat.div_add_mod]
    rcases Nat.mod_two_eq_zero_or_one c with z | z <;> rw [z] at e ⊢
    · exact .done (HasV.vec (Num.cast two fun x => by rw [e]; simp))
    · rw [Nat.one_mul]
      exact (add5 L _ y (fun _ => False) V two (fun i => u (h i)) (.const _)).out (HasV.vec (Num.cast (a := _) (fun i => .inl ⟨i, rfl⟩) fun x => by rw [e]; simp))
/-- This bounds the gates needed for the first `i` ranks in one group of the sampler. Each rank
selects one of the positions that are still zero. -/
theorem group {w : ℕ} {y : X → ℕ} (hn : n ≤ 2 ^ 20) (h : Num (w + 21) W y) : ∀ i, Cost ((∑ k ∈ Finset.range i, sums 21 (n - k)) * ((w + 21) * 5)) W
    (both (vec (bnum (w + 21) fun x => Slots.left w n (y x) i)) fun g => ∃ k, k < i ∧ vec (bnum 21 fun x => Slots.left w n (y x) k * (n - k) / 2 ^ w) g)
  | 0 => .done fun g q => q.elim (h.vec g) fun ⟨_, z, _⟩ => absurd z (Nat.not_lt_zero _)
  | i + 1 => by
    rw [Finset.sum_range_succ, Nat.add_mul]
    refine (group hn h i).bind fun V _ s => (times (hasV fun g q => s g (.inl q)) 21 (n - i) (by omega)).bind (m := 0) fun V' u r => .done fun g q => q.elim (HasV.vec (fun b => ?_) g) fun y => ?_
    · simp only [bnum, Slots.left, Nat.testBit_mod_two_pow]
      by_cases o : b.1 < w
      · simp only [o, decide_true, Bool.true_and]; exact hasV r b
      · simp only [o, decide_false, Bool.false_and]; exact .const _
    · obtain ⟨k, z, b, y⟩ := y
      rcases Nat.lt_or_ge k i with o | o
      · exact u (s g (.inr ⟨k, o, b, y⟩))
      · rw [y, show k = i by omega]
        simpa only [bnum, Nat.testBit_div_two_pow] using hasV r ⟨b + w, by omega⟩
/-- The gates for the ranks of group `g`, each of which takes one product with a constant. -/
def groupG (N t g : ℕ) : ℕ := (∑ k ∈ Finset.range (Slots.bitsOf t g / 64), sums 21 (N - 8 * g - k)) * ((Slots.bitsOf t g + 21) * 5)
/-- `wordG N t` is the number of gates used to compute the positions of the `t` ones in one secret
vector of length `N`. -/
def wordG (N t : ℕ) : ℕ := ∑ g ∈ Finset.range (t / 8), groupG N t g + ∑ j ∈ Finset.range t, j * 126
/-- `d` layers are enough for any one group of ranks, followed by the conversion of a rank into a
position. -/
def Quick (N t d : ℕ) : Prop := ∀ g < t / 8, groupG N t g + t * 126 ≤ d
instance : Decidable (Quick N t d) := by unfold Quick; exact Nat.decidableBallLT ..
/-- A circuit computes the positions of the ones of `l` sampled vectors from the sampler's bits, with
`wordG N t` gates for each vector. -/
theorem spotted (h8 : 8 ≤ t) (ht : t ≤ N) (hN : N ≤ 2 ^ 20) (hd : Quick N t d) {z : X → ℕ → Bit} (hz : HasV W z) :
    Ply (l * wordG N t) d W fun g => ∃ p, p < l ∧ ∃ j, j < t ∧ vec (bnum 21 fun x => spot N (Slots.rank N t fun c => z x (64 * (p * t) + c)) j) g := by
  rw [show l * wordG N t = ∑ _ ∈ Finset.range l, wordG N t by simp]
  refine Ply.all _ _ l fun p _ => ?_
  have d0 := hd 0 (by omega)
  have lt (k x) (q : k < t) := Slots.rank_lt h8 q ht fun c => z x (64 * (p * t) + c)
  refine ((Ply.all (d := d - t * 126) (groupG N t) _ (t / 8) fun g q => (Ply.of (group (n := N - 8 * g) (by omega) (has_num (Slots.bitsOf t g) (fun x c => z x (64 * (p * t) + (512 * g + c))) fun _ => hz _) (Slots.bitsOf t g / 64))).le
    (Nat.le_refl _) (Nat.le_sub_of_add_le (hd g q))).bind (d' := t * 126) fun V _ s => ?_).le (Nat.le_refl _) (by omega)
  have r (k) (q : k < t) : Num 21 V fun x => Slots.rank N t (fun c => z x (64 * (p * t) + c)) k % (N - k) := by
    have e : 8 * Slots.groupOf t k ≤ k ∧ Slots.groupOf t k < t / 8 ∧ k - 8 * Slots.groupOf t k < Slots.bitsOf t (Slots.groupOf t k) / 64 := by unfold Slots.bitsOf Slots.groupOf; split <;> omega
    refine Num.cast (fun i => s _ ⟨Slots.groupOf t k, e.2.1, .inr ⟨k - 8 * Slots.groupOf t k, e.2.2, i, rfl⟩⟩) fun x => ?_
    rw [Nat.mod_eq_of_lt (lt k x q), show N - 8 * Slots.groupOf t k - (k - 8 * Slots.groupOf t k) = N - k by omega]; rfl
  have m (k x) (q : k < t) := Nat.mod_lt (Slots.rank N t (fun c => z x (64 * (p * t) + c)) k) (show 0 < N - k by omega)
  exact Ply.all _ _ t fun j q => (Ply.of (lift_cost (L := 21) (r := fun k x => Slots.rank N t (fun c => z x (64 * (p * t) + c)) k % (N - k)) j _ V
    (fun k y => ⟨r k (by omega), fun x => by have := m k x (by omega); omega⟩) (r j q) fun x => by have := m j x q; omega)).le (Nat.le_refl _) (by omega)
/-- Some number of layers is always enough. -/
theorem quick : Quick N t (∑ g ∈ Finset.range (t / 8), groupG N t g + t * 126) := fun _ q => Nat.add_le_add_right (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 q)) _
/-- From a position `s`, at most 41002 gates give a test of `s = v` with one further gate for each
`v < 2 ^ 20`, the bit `a ≤ s` that tells in which half the position lies, and the bits that index
each block `n` of its matrix column. -/
theorem located {s : X → ℕ} (hN : N ≤ 2 ^ 20) (ha : a ≤ N) (lt : ∀ x, s x < N) (p : Num 21 W s) : ∃ T : Wires X, Cost 41002 W T ∧
    ∀ V : Wires X, (∀ g, T g → Has V g) → (∀ v, v < 2 ^ 20 → B1 1 V fun x => s x = v) ∧ (Has V fun x => bit (a ≤ s x)) ∧ ∀ n, HasV V fun x => Transform.prefixBits 1 ((s x + (2 ^ 20 - a)) % 2 ^ 20 + 2 ^ 32 * n) := by
  obtain ⟨T, c, e⟩ := hot p fun x => by have := lt x; omega
  refine ⟨_, (c.both (addc 21 (2 ^ 20 - a) _ (fun _ => False) _ p (.const _))).le (by omega), fun V r => ⟨e V fun g q => r g (.inl q), ?_, fun n i => ?_⟩⟩
  · exact cast (congrArg _ (funext fun x => bit_congr (by have := lt x; rw [ite_eq_right id]; exact (top_bit (L := 20) (c := s x + (2 ^ 20 - a) + 0) (by omega)).trans (by omega)))) (r _ (.inr ⟨20, rfl⟩))
  · have z (y : ℕ) : (1 + 256 * (y % 2 ^ 20 + 2 ^ 32 * n)).testBit i = if i.1 < 8 then (1).testBit i else if i.1 - 8 < 32 then (decide (i.1 - 8 < 20) && y.testBit (i - 8)) else n.testBit (i - 8 - 32) := by
      rw [Nat.add_comm, show 256 = 2 ^ 8 from rfl, Nat.testBit_two_pow_mul_add _ (by decide), Nat.add_comm, Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_mod_two_pow]
    simp only [Transform.prefixBits, z]
    by_cases q : 8 ≤ i.1 ∧ i.1 < 28
    · refine cast (congrArg _ (funext fun x => ?_)) (r _ (.inr ⟨⟨i - 8, by omega⟩, rfl⟩))
      simp only [bnum, bit, ite_false, Nat.add_zero, show ¬ i.1 < 8 by omega, show i.1 - 8 < 32 by omega, show i.1 - 8 < 20 by omega, ite_true, decide_true, Bool.true_and]
    · by_cases w : i.1 < 8
      · simp only [w, ite_true]; exact .const _
      · simp only [show ¬ i.1 - 8 < 20 by omega, decide_false, Bool.false_and]; exact .const _
end ShannonKEM.Gates
