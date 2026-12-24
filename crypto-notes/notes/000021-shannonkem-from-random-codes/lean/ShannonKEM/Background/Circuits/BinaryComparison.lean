import ShannonKEM.Background.Circuits.BinaryAddition
import ShannonKEM.Background.TableEntries
/-! This file bounds the number of gates needed for arithmetic on binary numbers of `L` bits: adding
two numbers, comparing two numbers, summing many numbers, and counting how many of several
conditions hold. Its main result, `best`, bounds the cost of finding the least of finitely many
numbers, together with the data attached to it. -/
noncomputable section
namespace ShannonKEM
open Classical Sum Counting
variable {X ι C : Type} {W T U : Wires X} {L n m c : ℕ} {a : X → ℕ}
/-- Compute `T`, and then compute `U` from the old wires and `T`. -/
theorem Cost.next (p : Cost n W T) (q : Cost m (ShannonKEM.both W T) U) : Cost (n + m) W U := p.bind fun _ up t => q.mono fun g h => h.elim (fun h => up (.inl h)) (t g)
theorem Has.old {g} (h : Has W g) : Has (both W T) g := h.imp_left .inl
theorem Has.new {g} (h : T g) : Has (both W T) g := .inl (.inr h)
/-- The wires `W` hold the lowest `L` binary digits of `a`. -/
abbrev Num (L : ℕ) (W : Wires X) (a : X → ℕ) : Prop := HasV W (bnum L a)
/-- The parity of a number is on its lowest wire. -/
theorem Num.low (h : Num (L + 1) W a) : B1 0 W fun x => a x % 2 = 1 := B1.congr (h 0).c1 fun x => by simp
/-- Half of a number is on its other wires. -/
theorem Num.half (h : Num (L + 1) W a) : Num L (both W T) fun x => a x / 2 := fun i => by simpa only [bnum, Fin.val_succ, Nat.testBit_succ] using (h i.succ).old
/-- Adding two numbers and a carry bit `p`, modulo `2 ^ L`, takes six gates for each digit. -/
theorem addv (L : ℕ) : ∀ (a b : X → ℕ) (p : X → Prop) (W : Wires X), Num L W a → Num L W b → (Has W fun x => bit (p x)) →
    Cost (L * 6) W (vec (bnum L fun x => a x + b x + if p x then 1 else 0)) := by
  induction L with
  | zero => exact fun _ _ _ _ _ _ _ => .done fun _ ⟨i, _⟩ => i.elim0
  | succ L ih =>
    intro a b p W ha hb hp
    have c1 := B1.op Iff (B1.op Iff ha.low hb.low) (hp.c1 (n := 0))
    have c2 := B1.op Or (B1.op And ha.low hb.low) (B1.op And (B1.op Or ha.low hb.low) (hp.c1 (n := 0)))
    refine ((Cost.both c1 (Cost.next c2 (ih _ _ _ _ ha.half hb.half (.new rfl)))).out fun g ⟨i, e⟩ => .inl (e ▸ ?_)).le (by omega)
    rcases i with ⟨_ | i, hi⟩
    · refine .inl (funext fun x => bit_congr ?_)
      simp only [Nat.testBit_zero, decide_eq_true_eq]; by_cases h : p x <;> simp only [h, ite_true, ite_false, iff_true, iff_false] <;> omega
    · refine .inr ⟨⟨i, by omega⟩, funext fun x => bit_congr ?_⟩
      rw [Nat.testBit_succ]; refine iff_of_eq (congrArg (fun n : ℕ => n.testBit i = true) ?_)
      by_cases h : p x <;> simp only [h, ite_true, ite_false, and_true, and_false, or_false] <;> split <;> omega
/-- Comparing two numbers takes four gates for each digit. The bit `p` decides a tie. -/
theorem ltv (L : ℕ) : ∀ (a b : X → ℕ) (p : X → Prop) (W : Wires X), Num L W a → Num L W b → (∀ x, a x < 2 ^ L ∧ b x < 2 ^ L) → (Has W fun x => bit (p x)) →
    B1 (L * 4) W fun x => a x < b x ∨ a x = b x ∧ p x := by
  induction L with
  | zero => exact fun a b p W _ _ h hp => B1.congr hp.c1 fun x => by have := h x; exact ⟨fun q => .inr ⟨by omega, q⟩, fun q => q.elim (by omega) (·.2)⟩
  | succ L ih =>
    intro a b p W ha hb h hp
    have c := B1.op Or (B1.op (fun u v => ¬ u ∧ v) ha.low hb.low) (B1.op And (B1.op Iff ha.low hb.low) (hp.c1 (n := 0)))
    refine Cost.le (Cost.next c (B1.congr (ih _ _ _ _ ha.half hb.half (fun x => by have := h x; omega) (.new rfl)) fun x => ?_)) (by omega)
    by_cases q : p x <;> simp only [q, and_true, and_false, or_false] <;> omega
/-- The cost of the sum, modulo `2 ^ L`, of `n` numbers that take `c` gates each. -/
theorem totv : ∀ (n : ℕ) (f : Fin n → X → ℕ), (∀ i, Cost c W (vec (bnum L (f i)))) → Cost (n * (c + L * 6)) W (vec (bnum L fun x => ∑ i, f i x))
  | 0, _, _ => .done (HasV.vec fun i => .const (bit ((0 : ℕ).testBit i = true)))
  | n + 1, f, h => ((((h 0).both (totv n _ fun i => h i.succ)).next (addv L _ _ (fun _ => False) _ (fun i => .new (.inl ⟨i, rfl⟩)) (fun i => .new (.inr ⟨i, rfl⟩)) (.const _))).out
      fun g ⟨i, e⟩ => .inl ⟨i, by simpa only [bnum, Fin.sum_univ_succ, ite_false, Nat.add_zero] using e⟩).le (by rw [Nat.succ_mul]; omega)
/-- The cost of counting, modulo `2 ^ L`, how many of `n` conditions hold, if each takes `c`
gates. -/
theorem cnv : ∀ (n : ℕ) (p : Fin n → X → Prop), (∀ i, B1 c W (p i)) → Cost (n * (c + L * 2)) W (vec (bnum L fun x => cn fun i => p i x))
  | 0, _, _ => .done (HasV.vec fun i => by simp only [bnum, cn_nil]; exact .const _)
  | n + 1, p, h => (((Cost.both (h 0) (cnv n _ fun i => h i.succ)).next (addc L 0 _ (p 0) _ (fun i => .new (.inr ⟨i, rfl⟩)) (.new (.inl rfl)))).out
      fun g ⟨i, e⟩ => .inl ⟨i, by simpa only [bnum, cn_succ (n := n), Nat.add_zero] using e⟩).le (by rw [Nat.succ_mul]; omega)
/-- A circuit selects a candidate for which the number `key` is least, and computes that number
together with the candidate's attached data `pay`. -/
theorem best [Fintype ι] [Fintype C] (u0 : C) (key : C → X → ℕ) (pay : C → X → ι → Bit) (lt : ∀ u x, key u x < 2 ^ L) (h : ∀ u, Cost c W (vec fun x => Sum.elim (bnum L (key u) x) (pay u x))) :
    ∃ s : X → C, (∀ x u, key (s x) x ≤ key u x) ∧ Cost ((Nat.card C + 1) * (c + L * 4 + (L + Nat.card ι) * 3)) W (vec fun x => Sum.elim (bnum L (key (s x)) x) (pay (s x) x)) := by
  have k (l : List C) : ∃ s : X → C, (∀ x, ∀ u ∈ l, key (s x) x ≤ key u x) ∧ Cost ((l.length + 1) * (c + L * 4 + (L + Nat.card ι) * 3)) W (vec fun x => Sum.elim (bnum L (key (s x)) x) (pay (s x) x)) := by
    induction l with
    | nil => exact ⟨fun _ => u0, fun _ => nofun, (h u0).le (by simp only [List.length_nil]; omega)⟩
    | cons u l ih =>
      obtain ⟨s, p, q⟩ := ih
      refine ⟨fun x => if key u x < key (s x) x then u else s x, fun x v w => ?_, ((q.both (h u)).next (Cost.next (ltv L (key u) (fun x => key (s x) x) (fun _ => False) _
        (fun i => .new (.inr ⟨inl i, rfl⟩)) (fun i => .new (.inl ⟨inl i, rfl⟩)) (fun x => ⟨lt _ _, lt _ _⟩) (.const _))
        (Cost.vec (n := 3) fun i => C1.congr (C1.mux (n := 0) (m := 0) (· = 1) (.new rfl) (Has.c1 (.old (.new (.inr ⟨i, rfl⟩)))) (Has.c1 (.old (.new (.inl ⟨i, rfl⟩))))) fun x => ?_))).le
        (by rw [Nat.card_sum, Nat.card_fin, List.length_cons, Nat.succ_mul (l.length + 1)]; omega)⟩
      · rcases List.mem_cons.1 w with rfl | w
        · dsimp only; split <;> omega
        · have := p x v w; dsimp only; split <;> omega
      · simp only [bit_one, and_false, or_false]; split <;> rfl
  rw [← length_elements (α := C)]
  exact (k (elements C)).imp fun s q => ⟨fun x u => q.1 x u (enum_spec.2 u), q.2⟩
end ShannonKEM
