import ShannonKEM.DecryptionFailures.OneBlock.Ranks
import ShannonKEM.Background.Circuits.BinaryComparison
/-! This file bounds the cost of circuits for parts of the message decoder: comparing numbers,
looking up a value such as the metric of a symbol and sorting symbols. The theorem `sorted` gives a
circuit that lists the first symbols in order of increasing metric, with ties resolved by a
tie-breaking value. -/
noncomputable section
namespace ShannonKEM.ReedSolomon
open Classical Counting Sum
variable {X C ι : Type} {W : Wires X} {h u m B c : ℕ}
theorem size_sy : Nat.card (Symbol h) = 2 ^ h := by simp
/-- The bits of a constant cost nothing. -/
theorem numc (v : ℕ) : Num B W fun _ => v := fun _ => .const _
/-- Comparing two numbers takes four gates for each bit. -/
theorem lessv {a b : X → ℕ} (ha : Num B W a) (hb : Num B W b) (q : ∀ x, a x < 2 ^ B ∧ b x < 2 ^ B) : B1 (B * 4) W fun x => a x < b x :=
  (ltv B a b (fun _ => False) W ha hb q (.const _)).congr fun x => by simp
/-- Choosing between two numbers by such a comparison takes seven gates for each bit. -/
theorem muxv {a b a' b' f : X → ℕ} (ha : Num B W a) (hb : Num B W b) (q : ∀ x, a x < 2 ^ B ∧ b x < 2 ^ B) (ha' : Num B W a') (hb' : Num B W b') (e : ∀ x, f x = if a x < b x then a' x else b' x) :
    Cost (B * 7) W (vec (bnum B f)) :=
  (Cost.next (lessv ha hb q) (Cost.vec (n := 3) fun i => C1.congr (C1.mux (n := 0) (m := 0) (· = 1) (show Has _ fun x => bit (a x < b x) from .new rfl) (ha' i).old.c1 (hb' i).old.c1) fun x => by
    simp only [bit_one, bnum, e]; split <;> rfl)).le (by rw [Nat.card_fin]; omega)
/-- Testing two strings for equality takes two gates for each bit. -/
theorem sameV [Fintype ι] {a b : X → ι → Bit} (ha : HasV W a) (hb : HasV W b) : B1 (Nat.card ι * 2) W fun x => a x = b x :=
  (B1.all (fun j x => a x j = b x j) fun j => Has.op (fun u v => bit (u = v)) (ha j) (hb j)).congr fun x => ⟨funext, congrFun⟩
/-- The cost of looking up a symbol in a table of `2 ^ h` numbers that are on wires. -/
theorem lookV {a : X → Symbol h} (ha : HasV W a) (f : Symbol h → X → ℕ) (hf : ∀ v, Num B W (f v)) : Cost (2 ^ h * (h * 2) + B * (2 ^ h * 2)) W (vec (bnum B fun x => f (a x) x)) :=
  ((Cost.vec (v := fun x (v : Symbol h) => bit (a x = v)) fun v => sameV ha fun _ => .const _).next (Cost.vec fun i : Fin B =>
    B1.congr (B1.any (fun (v : Symbol h) x => a x = v ∧ (f v x).testBit i = true) fun v => B1.op And (Has.c1 (n := 0) (.new ⟨v, rfl⟩)) ((hf v i).old.c1 (n := 0))) fun x =>
      ⟨fun ⟨v, e, q⟩ => e ▸ q, fun q => ⟨_, rfl, q⟩⟩)).le (by simp only [size_sy, Nat.card_fin]; exact Nat.le_refl _)
/-- The binary digits of `toNumber x n` are the bits of `x`. -/
theorem num_bit (n : ℕ) (x : ℕ → Bit) (i : ℕ) (inside : i < n) :
    bit ((toNumber x n).testBit i = true) = x i := by
  rw [testBit_toNumber x inside]
  rcases F01 (x i) with e | e <;> simp [e, bit]
/-- Different symbols have different ranks. -/
theorem idx_inj {s : Symbol h → ℕ} {p a b : Symbol h} (e : symbolRank s p a = symbolRank s p b) : a = b := by
  have lt (a b : Symbol h) (q : s a < s b ∨ s a = s b ∧ val (a + p) < val (b + p)) :
      symbolRank s p a < symbolRank s p b := by
    refine Finset.card_lt_card ⟨fun v => ?_, fun subset => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · simpa using subset (Finset.mem_filter.2 ⟨Finset.mem_univ a, q⟩)
  have x := lt a b
  have y := lt b a
  exact add_right_cancel (val_inj (a := a + p) (b := b + p) (by omega))
/-- The gates that list the best `2 ^ l` of `2 ^ h` symbols, by comparing every pair. -/
def sortG (h l : ℕ) : ℕ := 2 ^ h * h + (2 ^ h * (2 ^ h * (h * 6 + 62)) + 2 ^ l * (h * (2 ^ h * (h * 8 + 10))))
/-- The symbols at the first `2 ^ l` ranks, for the metric `s` and the tie-breaking value `p`, can
be computed at cost `sortG h l`. -/
theorem sorted {l : ℕ} (hl : l ≤ h) {s : X → Symbol h → ℕ} {p : X → Symbol h} (hs : ∀ a, Num 15 W (s · a)) (bd : ∀ x a, s x a < 2 ^ 15) (hp : HasV W p) :
    ∃ t : X → ℕ → Symbol h, (∀ x a, t x (symbolRank (s x) (p x) a) = a) ∧ Cost (sortG h l) W (ent fun x (r : Fin (2 ^ l)) => t x r) := by
  obtain ⟨_, rfl, e, e', e1, e2⟩ := equiv_fin (Symbol h)
  have i (x a) : symbolRank (s x) (p x) a = _ := (symbolRank_eq ..).trans (cn_bij e e' e1 e2 _)
  have lt (x a) : symbolRank (s x) (p x) a < 2 ^ (h + 1) := by rw [i]; exact Nat.lt_of_le_of_lt (cn_le _) (by rw [size_sy]; exact Nat.pow_lt_pow_right (by decide) (by omega))
  refine ⟨fun x r j => bit (∃ a, (¬ symbolRank (s x) (p x) a < r ∧ ¬ r < symbolRank (s x) (p x) a) ∧ a j = 1), fun x a => funext fun j => ?_, ?_⟩
  · rcases F01 (a j) with q | q <;> rw [q]
    · exact ite_eq_right fun ⟨b, w, v⟩ => by rw [idx_inj (s := s x) (p := p x) (a := b) (b := a) (by omega), q] at v; exact absurd v (by decide)
    · exact ite_eq_left ⟨a, by omega, q⟩
  refine ((Cost.ent (M := fun x a => bnum h (fun x => val (a + p x)) x) fun a j => (C1.un (n := 0) (a j + ·) (hp j).c1).congr fun x => ((num_bit h _ j j.2).trans (dite_eq_left j.2)).symm).bind fun V up t =>
    (Cost.all (fun a => vec (bnum (h + 1) fun x => symbolRank (s x) (p x) a)) fun a => (by
      simp only [i]
      exact cnv _ _ fun b => Cost.next (lessv (hasM t (e b)) (hasM t a) fun _ => ⟨Scheme.num_lt .., Scheme.num_lt ..⟩) (ltv 15 _ _ _ _ (fun j => (up (hs (e b) j)).old) (fun j => (up (hs a j)).old) (fun x => ⟨bd .., bd ..⟩) (.new rfl)) :
      Cost (Nat.card (Symbol h) * (h * 4 + 15 * 4 + (h + 1) * 2)) _ _)).bind fun V _ t => Cost.ent fun (r : Fin (2 ^ l)) j => B1.any (n := h * 8 + 9) _ fun a => ?_).le ?_
  · have r1 : r.1 < 2 ^ (h + 1) := Nat.lt_of_lt_of_le r.2 (Nat.pow_le_pow_right (by decide) (by omega))
    have n : Num (h + 1) V fun x => symbolRank (s x) (p x) a := fun j => t _ ⟨a, j, rfl⟩
    exact (B1.op (fun u v => (¬ u ∧ ¬ v) ∧ a j = 1) (lessv n (numc r) fun x => ⟨lt .., r1⟩) (lessv (numc r) n fun x => ⟨r1, lt ..⟩)).le (by omega)
  · simp only [size_sy, Nat.card_fin, sortG, Nat.zero_add, Nat.mul_one, show h * 4 + 15 * 4 + (h + 1) * 2 = h * 6 + 62 by omega]; exact Nat.le_refl _
end ShannonKEM.ReedSolomon
