import LossyFunctions.Hybrids.Strings
import Shared.Complexity.Bits.Binary
import Shared.Complexity.PolyTime.Binary.Nat
import Shared.Complexity.PolyTime.Circuit.Netlist

/-!
# Small circuits for numbers in binary
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

theorem fit_bin {b m x : ℕ} (h : x < 2 ^ b) : fit m (bin b x) = bin m x := by
  funext j
  rw [fit_apply]
  split_ifs with lt
  · rfl
  · simp [bin, binDigit, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right Nat.two_pos (not_lt.1 lt)))]

/-- The four operations of arithmetic. -/
def arithmetic (b : ℕ) (p : Str b × Str b) : Str b × Str b × Str b × Str b :=
  (bin b (num p.1 + num p.2), bin b (num p.1 - num p.2), bin b (num p.1 * num p.2), bin b (num p.1 / num p.2))

theorem hasCirc_arithmetic : ∃ c, ∀ b, HasCirc (arithmetic b) (poly c b) := by
  have hb : PTime enc fun p : Σ b, Str b × Str b => p.1 := PTree.self.fst
  have hx := btime_num (x := fun p : Σ b, Str b × Str b => p.2.1) hb PTree.self.snd.fst
  have hy := btime_num (x := fun p : Σ b, Str b × Str b => p.2.2) hb PTree.self.snd.snd
  exact PolyTime.hasCirc (f := arithmetic) ((ptime_bin hb (hx.addNat hy)).pair ((ptime_bin hb (hx.subNat hy)).pair
    ((ptime_bin hb (hx.mulNat hy)).pair (ptime_bin hb (hx.divNat hy))))).polyTime

variable [Regime] {s t : Scale} {X Y : Index → Type} [∀ i, Bits (X i)] [∀ i, Bits (Y i)] {m c : Index → ℕ}
  {f g : ∀ i, X i → ℕ}

/-- A small circuit computes the binary digits of `f`. -/
def SmallNat (s : Scale) (f : ∀ i, X i → ℕ) : Prop :=
  ∃ b : Index → ℕ, (∀* i, ∀ x, f i x < 2 ^ b i) ∧ Small s fun i x => bin (b i) (f i x)

@[small_rule] theorem Exp.num {x : ∀ i, Str (m i)} (hm : Poly s m) : Exp s fun i => num (x i) :=
  ⟨m, hm, .of_forall fun _ => (num_lt _).le⟩

@[small_rule] theorem Poly.val {j : ∀ i, Fin (m i)} (hm : Poly s m) : Poly s fun i => (j i).val :=
  hm.of_le (.of_forall fun i => (j i).2.le)

namespace SmallNat

theorem dom (h : SmallNat s f) : Short s X := h.elim fun _ h => h.2.dom

theorem congr' (h : SmallNat s f) (e : ∀* i, ∀ x, g i x = f i x) : SmallNat s g :=
  h.imp fun _ h => ⟨(h.1.and e).mono fun _ h x => by rw [h.2]; exact h.1 x, h.2.congr' (e.mono fun _ e x => by rw [e])⟩

theorem congr (h : SmallNat s f) (e : ∀ i x, g i x = f i x) : SmallNat s g := h.congr' (.of_forall e)

theorem call {h : ∀ i, Y i → ℕ} (hh : SmallNat t h) (f : ∀ i, X i → Y i) (le : t ≤ s) (hf : Small s f) :
    SmallNat s fun i x => h i (f i x) :=
  hh.imp fun _ h => ⟨h.1.mono fun _ h _ => h _, h.2.call f le hf⟩

theorem const (c : Index → ℕ) (hX : Short s X) (hc : Exp s c) : SmallNat s fun i (_ : X i) => c i := by
  obtain ⟨p, hp, le⟩ := hc
  exact ⟨fun i => p i + 1, le.mono fun _ h _ => h.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)),
    .const _ hX (.tuple (hp.add (.const 1)) .const)⟩

@[small_rule] theorem num {y : ∀ i, X i → Str (m i)} (hy : Small s y) : SmallNat s fun i x => Complexity.num (y i x) :=
  ⟨m, .of_forall fun _ _ => num_lt _, by simpa using hy⟩

@[small_rule] theorem val {j : ∀ i, X i → Fin (m i)} (hj : Small s j) : SmallNat s fun i x => (j i x).val := by
  refine ⟨fun i => Nat.clog 2 (m i), .of_forall fun i x => (j i x).2.trans_le (Nat.le_pow_clog (by decide) _), ?_⟩
  refine (hj.wires (Z := fun i => Str (Nat.clog 2 (m i))) (fun i y k => bit (α := Fin (m i)) k y)
    (fun _ => .pi fun _ => .bit _ .id) (.tuple (by simpa using hj.cod.poly) .const)).congr fun i x => funext fun k => ?_
  show binDigit (j i x).val k.val = (((j i x).val / 2 ^ k.val : ℕ) : F2)
  rw [binDigit, Nat.testBit_eq_decide_div_mod_eq, ← ZMod.natCast_mod]
  rcases Nat.mod_two_eq_zero_or_one ((j i x).val / 2 ^ k.val) with h | h <;> simp [h]

@[small_rule] theorem bin (hm : Poly s m) (hf : SmallNat s f) : Small s fun i x => Complexity.bin (m i) (f i x) := by
  obtain ⟨b, lt, hb⟩ := hf
  exact (Small.fit hm hb).congr' (lt.mono fun _ lt x => (fit_bin (lt x)).symm)

/-- All four operations, with enough digits for the results. -/
theorem operations (hf : SmallNat s f) (hg : SmallNat s g) : ∃ b : Index → ℕ,
    (∀* i, ∀ x, f i x + g i x < 2 ^ b i ∧ f i x * g i x < 2 ^ b i) ∧ Small s fun i x =>
      (Complexity.bin (b i) (f i x + g i x), Complexity.bin (b i) (f i x - g i x), Complexity.bin (b i) (f i x * g i x),
        Complexity.bin (b i) (f i x / g i x)) := by
  obtain ⟨⟨a, la, ha⟩, b, lb, hb⟩ := And.intro hf hg
  have length := ha.cod.length.add hb.cod.length
  have room : ∀* i, ∀ x, f i x + g i x < 2 ^ (a i + b i) ∧ f i x * g i x < 2 ^ (a i + b i) := by
    filter_upwards [la, lb] with i la lb x
    have := Nat.mul_le_mul (Nat.succ_le_of_lt (la x)) (Nat.succ_le_of_lt (lb x))
    rw [← pow_add, Nat.succ_mul, Nat.mul_succ] at this
    omega
  obtain ⟨c, hc⟩ := hasCirc_arithmetic
  have word : Short s fun i => Str (a i + b i) := .tuple length .const
  have circuit : Small s fun i => arithmetic (a i + b i) :=
    ⟨word.prod word, word.prod (word.prod (word.prod word)), _, (length.pow c).add (.const c), .of_forall fun _ => hc _⟩
  refine ⟨_, room, (circuit.comp ((bin length hf).pair (bin length hg))).congr' (room.mono fun i room x => ?_)⟩
  have := (room x).1
  simp only [arithmetic, num_bin (show f i x < 2 ^ (a i + b i) by omega), num_bin (show g i x < 2 ^ (a i + b i) by omega)]

@[small_rule] theorem add (hf : SmallNat s f) (hg : SmallNat s g) : SmallNat s fun i x => f i x + g i x :=
  (hf.operations hg).imp fun _ h => ⟨h.1.mono fun _ h x => (h x).1, h.2.fst⟩

@[small_rule] theorem sub (hf : SmallNat s f) (hg : SmallNat s g) : SmallNat s fun i x => f i x - g i x :=
  (hf.operations hg).imp fun _ h =>
    ⟨h.1.mono fun _ h x => ((Nat.sub_le _ _).trans (Nat.le_add_right _ _)).trans_lt (h x).1, h.2.snd.fst⟩

@[small_rule] theorem mul (hf : SmallNat s f) (hg : SmallNat s g) : SmallNat s fun i x => f i x * g i x :=
  (hf.operations hg).imp fun _ h => ⟨h.1.mono fun _ h x => (h x).2, h.2.snd.snd.fst⟩

@[small_rule] theorem div (hf : SmallNat s f) (hg : SmallNat s g) : SmallNat s fun i x => f i x / g i x :=
  (hf.operations hg).imp fun _ h =>
    ⟨h.1.mono fun _ h x => ((Nat.div_le_self _ _).trans (Nat.le_add_right _ _)).trans_lt (h x).1, h.2.snd.snd.snd⟩

@[small_rule] theorem min (hf : SmallNat s f) (hg : SmallNat s g) : SmallNat s fun i x => Min.min (f i x) (g i x) :=
  (hf.sub (hf.sub hg)).congr fun _ _ => by omega

@[small_rule] theorem eq (hf : SmallNat s f) (hg : SmallNat s g) : Small s fun i x => f i x = g i x := by
  obtain ⟨b, room, hb⟩ := hf.operations hg
  refine ((bin hb.cod.left.length hf).eq (bin hb.cod.left.length hg)).congr' (room.mono fun i room x => ?_)
  have := (room x).1
  exact propext ⟨congrArg _, bin_injOn (by omega) (by omega)⟩

@[small_rule] theorem le (hf : SmallNat s f) (hg : SmallNat s g) : Small s fun i x => f i x ≤ g i x :=
  ((hf.min hg).eq hf).congr fun _ _ => propext (by omega)

@[small_rule] theorem lt (hf : SmallNat s f) (hg : SmallNat s g) : Small s fun i x => f i x < g i x :=
  (hg.le hf).not.congr fun _ _ => propext (by omega)

/-- A threshold may be any number at all. -/
@[small_rule] theorem lt_const (hf : SmallNat s f) : Small s fun i x => f i x < c i := by
  obtain ⟨b, lt, hb⟩ := _root_.id hf
  refine (hf.lt (const (fun i => Min.min (c i) (2 ^ b i)) hf.dom (.min_right ((Exp.const 2).pow hb.cod.length)))).congr' ?_
  exact lt.mono fun i lt x => propext (by have := lt x; omega)

@[small_rule] theorem const_le (hf : SmallNat s f) : Small s fun i x => c i ≤ f i x :=
  (hf.lt_const (c := c)).not.congr fun _ _ => propext (by omega)

@[small_rule] theorem le_const (hf : SmallNat s f) : Small s fun i x => f i x ≤ c i :=
  (hf.lt_const (c := fun i => c i + 1)).congr fun _ _ => propext (by omega)

@[small_rule] theorem const_lt (hf : SmallNat s f) : Small s fun i x => c i < f i x :=
  (hf.le_const (c := c)).not.congr fun _ _ => propext (by omega)

@[small_rule] theorem eq_const (hf : SmallNat s f) : Small s fun i x => f i x = c i :=
  ((hf.le_const (c := c)).and (hf.const_le (c := c))).congr fun _ _ => propext (by omega)

@[small_rule] theorem ite {p : ∀ i, X i → Prop} {dec : ∀ i x, Decidable (p i x)} (hp : Small s p) (hf : SmallNat s f)
    (hg : SmallNat s g) : SmallNat s fun i x => if p i x then f i x else g i x := by
  obtain ⟨b, room, hb⟩ := hf.operations hg
  refine ⟨b, room.mono fun i room x => ?_, (Small.ite (dec := dec) hp (bin hb.cod.left.length hf) (bin hb.cod.left.length hg)).congr
    fun _ _ => apply_ite _ _ _ _⟩
  have := (room x).1
  dsimp only
  split_ifs <;> omega

@[small_rule] theorem sum {f : ∀ i, X i → Fin (m i) → ℕ} (hm : Poly s m)
    (hf : SmallNat s fun i (p : X i × Fin (m i)) => f i p.1 p.2) : SmallNat s fun i x => ∑ j, f i x j := by
  obtain ⟨b, lt, hb⟩ := hf
  have hX := hb.dom.left
  have length := hm.add hb.cod.length
  have word : Short s fun i => Str (m i + b i) := .tuple length .const
  let term (i) (j : ℕ) (x : X i) : ℕ := if h : j < m i then f i x ⟨j, h⟩ else 0
  have terms (j : Index → ℕ) : SmallNat s fun i => term i (j i) := by
    refine ⟨b, lt.mono fun i lt x => ?_, ((Small.tuple (f := fun i x j => Complexity.bin (b i) (f i x j)) hm hb).wires
      (fun i v => if h : j i < m i then v ⟨j i, h⟩ else Complexity.bin (b i) 0) (fun i => ?_) hb.cod).congr fun i x => ?_⟩
    · dsimp only [term]; split_ifs; exacts [lt (x, _), Nat.two_pow_pos _]
    · split_ifs; exacts [IsProj.apply _, .const _]
    · dsimp only [term]; split_ifs <;> rfl
  have state := Small.id (hX.prod word)
  refine ⟨fun i => m i + b i, lt.mono fun i lt x => ?_, (Small.loop
    (fun i j x => Complexity.bin (m i + b i) (∑ k ∈ Finset.range j, term i k x))
    (fun i j p => Complexity.bin (m i + b i) (Complexity.num p.2 + term i j p.1)) hm
    ((Small.const (fun i => Complexity.bin (m i + b i) 0) hX word).congr (by simp))
    (fun j _ => bin length ((num state.snd).add ((terms j).call _ le_rfl state.fst))) fun i j _ x => ?_).congr fun i x => ?_⟩
  · calc ∑ j, f i x j ≤ ∑ _j : Fin (m i), 2 ^ b i := Finset.sum_le_sum fun j _ => (lt (x, j)).le
      _ = m i * 2 ^ b i := by simp
      _ < _ := by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
  · dsimp only
    rw [Finset.sum_range_succ, num_bin_eq_mod, ← bin_mod _ (_ % _ + _), Nat.mod_add_mod, bin_mod]
  · simp [Finset.sum_range, term]

end SmallNat

end LossyFunctions
