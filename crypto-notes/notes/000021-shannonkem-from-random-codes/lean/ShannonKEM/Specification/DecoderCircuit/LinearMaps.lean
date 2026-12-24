import ShannonKEM.DecryptionFailures.OneBlock.Ranks
import ShannonKEM.Background.Circuits.BinaryComparison
/-! This file bounds the number of test patterns of the message decoder, and the circuit cost of
additive maps. By `fits`, at most `n.choose k * (k.choose a * ways l a c)` patterns name a symbol in exactly
`k` of `n` inner blocks and alter exactly `a` of these, using ranks, counted from 0, whose bit
lengths are each at most `l` and sum to at most `c`. By `linear`, an additive map on bit vectors
costs at most twice the product of its input and output lengths, and `wordCost` applies this to the
encoding map of a linear code. -/
noncomputable section
namespace ShannonKEM.ReedSolomon
open Classical Counting ShannonKEM.Tables.Metrics
variable {α β X ι κ : Type} {W : Wires X} {h n k e N A : ℕ}
/-- The number of lists of `a` nonzero ranks whose bit lengths are each at most `l` and sum to at
most `c`. -/
def ways (l a : ℕ) : ℕ → ℕ := a.rec (fun _ => 1) fun _ go c => NoiseLaw.force c fun c => ns (fun j => cond (j.blt c) (2 ^ j * go (c - (j + 1))) 0) l
/-- A list of at most `N` elements contains everything with the property `p`. -/
def Cov (N : ℕ) (p : α → Prop) : Prop := ∃ l : List α, l.length ≤ N ∧ ∀ a, p a → a ∈ l
theorem Cov.mono {p q : α → Prop} (c : Cov A p) (l : A ≤ N) (w : ∀ a, q a → p a) : Cov N q := c.imp fun _ x => ⟨Nat.le_trans x.1 l, fun a y => x.2 a (w a y)⟩
theorem Cov.none {p : α → Prop} (w : ∀ a, ¬ p a) : Cov N p := ⟨[], Nat.zero_le _, fun a y => absurd y (w a)⟩
theorem Cov.or {p q : α → Prop} (c : Cov A p) (d : Cov N q) : Cov (A + N) fun a => p a ∨ q a :=
  let ⟨l, a, b⟩ := c; let ⟨l', a', b'⟩ := d; ⟨l ++ l', by rw [List.length_append]; omega, fun x y => List.mem_append.2 (y.imp (b x) (b' x))⟩
/-- Fixing the first entry of a tuple does not raise the count. -/
theorem Cov.cons {p : (Fin n → α) → Prop} (c : Cov N p) (r : α) : Cov N fun π : Fin (n + 1) → α => π 0 = r ∧ p fun i => π i.succ :=
  let ⟨l, a, b⟩ := c; ⟨l.map fun π => Fin.cases r π, by rwa [List.length_map], fun π y => List.mem_map.2 ⟨_, b _ y.2, funext (Fin.cases y.1.symm fun _ => rfl)⟩⟩
/-- The counts of `k` cases add up. -/
theorem Cov.ns {f : ℕ → ℕ} {p : ℕ → α → Prop} (c : ∀ j, Cov (A * f j) (p j)) : ∀ k, Cov (A * ns f k) fun a => ∃ j, j < k ∧ p j a
  | 0 => .none nofun
  | k + 1 => ((Cov.ns c k).or (c k)).mono (Nat.le_of_eq (Nat.mul_add ..).symm) fun a ⟨j, x, y⟩ => if q : j = k then .inr (q ▸ y) else .inl ⟨j, by omega, y⟩
/-- The same, if all cases have one bound. -/
theorem Cov.rep {p : ℕ → α → Prop} (c : ∀ j, Cov N (p j)) : ∀ k, Cov (k * N) fun a => ∃ j, j < k ∧ p j a
  | 0 => .none nofun
  | k + 1 => ((Cov.rep c k).or (c k)).mono (Nat.le_of_eq (Nat.succ_mul ..).symm) fun a ⟨j, x, y⟩ => if q : j = k then .inr (q ▸ y) else .inl ⟨j, by omega, y⟩
/-- A test pattern `π` has 0 for an erased block, and otherwise one more than the rank that it names.
Here it keeps `k` blocks and alters `a` of them. The bit lengths of its ranks are at most `l`, with
sum at most `c`. -/
def Fit (l k a c : ℕ) (π : Fin n → ℕ) : Prop := (cn fun i => π i ≠ 0) = k ∧ (cn fun i => 2 ≤ π i) = a ∧ (∀ i, Nat.size (π i - 1) ≤ l) ∧ (∑ i, Nat.size (π i - 1)) ≤ c
/-- What is left of a pattern without its first block. -/
theorem Fit.tail {l a c k' a' c' : ℕ} {π : Fin (n + 1) → ℕ} (f : Fit l k a c π) (x : k = k' + if π 0 = 0 then 0 else 1) (y : a = a' + if 2 ≤ π 0 then 1 else 0) (z : c ≤ c' + Nat.size (π 0 - 1)) : Fit l k' a' c' fun i : Fin n => π i.succ := by
  obtain ⟨p, q, r, s⟩ := f
  rw [cn_succ] at p q; rw [Fin.sum_univ_succ] at s
  unfold Fit; dsimp only
  refine ⟨?_, ?_, fun i => r _, by omega⟩
  · by_cases o : π 0 = 0
    · rw [ite_eq_right (· o)] at p; rw [ite_eq_left o] at x; omega
    · rw [ite_eq_left o] at p; rw [ite_eq_right o] at x; omega
  · by_cases o : 2 ≤ π 0
    · rw [ite_eq_left o] at q y; omega
    · rw [ite_eq_right o] at q y; omega
theorem size_eq_log2_add_one {m : ℕ} (hm : m ≠ 0) : m.size = m.log2 + 1 :=
  le_antisymm (Nat.size_le.2 Nat.lt_log2_self) (Nat.lt_size.2 (Nat.log2_self_le hm))
/-- To count the patterns, choose the kept blocks, then the altered ones, then their ranks. -/
theorem fits (l : ℕ) : ∀ n k a c, Cov (Nat.choose n k * (Nat.choose k a * ways l a c)) (Fit (n := n) l k a c)
  | 0, 0, 0, _ => ⟨[Fin.elim0], Nat.le_refl 1, fun _ _ => List.mem_singleton.2 (funext nofun)⟩
  | 0, _ + 1, _, _ => .none fun _ f => by have := f.1; rw [cn_nil] at this; omega
  | 0, 0, _ + 1, _ => .none fun _ f => by have := f.2.1; rw [cn_nil] at this; omega
  | n + 1, 0, a, c => ((fits l n 0 a c).cons 0).mono (by rw [Nat.choose_zero_right, Nat.choose_zero_right]) fun π f =>
    have o : π 0 = 0 := byContradiction fun o => by have := cn_one (p := fun i => π i ≠ 0) o; have := f.1; omega
    ⟨o, f.tail (by simp [o]) (by simp [o]) (by omega)⟩
  | n + 1, k + 1, 0, c => (((fits l n (k + 1) 0 c).cons 0).or ((fits l n k 0 c).cons 1)).mono (by rw [Nat.choose_succ_succ', Nat.choose_zero_right, Nat.choose_zero_right, Nat.add_mul]; omega) fun π f =>
    have o : ¬ 2 ≤ π 0 := fun o => by have := cn_one (p := fun i => 2 ≤ π i) o; have := f.2.1; omega
    if q : π 0 = 0 then .inl ⟨q, f.tail (by simp [q]) (by simp [q]) (by omega)⟩ else .inr ⟨by omega, f.tail (by simp [q]) (by simp [o]) (by omega)⟩
  | n + 1, k + 1, a + 1, c => by
    have t := Cov.ns (A := Nat.choose n k * Nat.choose k a) (f := fun j => cond (j.blt c) (2 ^ j * ways l a (c - (j + 1))) 0)
      (p := fun j (π : Fin (n + 1) → ℕ) => j < c ∧ ∃ r, r < 2 ^ j ∧ π 0 = 2 ^ j + r + 1 ∧ Fit l k a (c - (j + 1)) fun i : Fin n => π i.succ) (fun j => by
        cases o : j.blt c
        · exact .none fun _ y => by rw [Nat.blt_eq.mpr y.1] at o; cases o
        · exact (Cov.rep (fun r => (fits l n k a (c - (j + 1))).cons (2 ^ j + r + 1)) (2 ^ j)).mono (Nat.le_of_eq (by rw [Bool.cond_true]; ac_rfl)) fun _ y => y.2) l
    refine ((((fits l n (k + 1) (a + 1) c).cons 0).or ((fits l n k (a + 1) c).cons 1)).or t).mono (Nat.le_of_eq ?_) fun π f => ?_
    · rw [show ns _ l = ways l (a + 1) c from (NoiseLaw.force_eq c fun c => ns (fun j => cond (j.blt c) (2 ^ j * ways l a (c - (j + 1))) 0) l).symm,
        Nat.choose_succ_succ' n, Nat.choose_succ_succ' k]
      ring
    · by_cases q : π 0 = 0
      · exact .inl (.inl ⟨q, f.tail (by simp [q]) (by simp [q]) (by omega)⟩)
      by_cases o : 2 ≤ π 0
      · have z : π 0 - 1 ≠ 0 := by omega
        have e : Nat.size (π 0 - 1) = (π 0 - 1).log2 + 1 := size_eq_log2_add_one z
        have u := Nat.log2_self_le z
        have v := Nat.lt_log2_self (n := π 0 - 1)
        have r := f.2.2.1 0
        have s := f.2.2.2
        rw [Fin.sum_univ_succ] at s; rw [Nat.pow_succ] at v
        exact .inr ⟨(π 0 - 1).log2, by omega, by omega, π 0 - 1 - 2 ^ (π 0 - 1).log2, by omega, by omega, f.tail (by simp [q]) (by simp [o]) (by omega)⟩
      · exact .inl (.inr ⟨by omega, f.tail (by simp [q]) (by simp [o]) (by omega)⟩)
/-- An additive function of bits is an inner product. -/
theorem exists_dotProduct_eq [Fintype ι] (f : (ι → Bit) → Bit) (ad : ∀ a b, f (a + b) = f a + f b) :
    ∃ y, ∀ u, y ⬝ᵥ u = f u :=
  ((dotProductEquiv Bit ι).surjective ((AddMonoidHom.mk' f ad).toZModLinearMap 2)).imp
    fun _ => LinearMap.congr_fun
/-- An additive map costs two gates for each entry of its matrix. -/
theorem linear [Fintype ι] [Fintype κ] (f : (ι → Bit) → κ → Bit) (ad : ∀ a b, f (a + b) = f a + f b)
    {v : X → ι → Bit} (hv : HasV W v) :
    Cost (Nat.card κ * (Nat.card ι * 2)) W (vec fun x => f (v x)) := by
  refine Cost.vec fun j => ?_
  obtain ⟨y, hy⟩ := exists_dotProduct_eq (f · j) fun a b => congrFun (ad a b) j
  exact (C1.dot (x := fun _ => y) (fun _ => .const _) hv).congr fun x => hy (v x)
/-- So this is the cost of any additive map from `k` symbols to `n` symbols. -/
theorem addCost {w : (Fin k → Symbol h) → Fin n → Symbol h} (ad : ∀ c c' i, w (fun j => c j + c' j) i = w c i + w c' i) {c : X → Fin k → Symbol h} (hc : HasM W c) : Cost (n * h * (k * h * 2)) W (ent fun x => w (c x)) := by
  have := linear (fun (u : Fin k × Fin h → Bit) (p : Fin n × Fin h) => w (fun i j => u (i, j)) p.1 p.2) (fun a b => funext fun p => congrFun (ad (fun i j => a (i, j)) (fun i j => b (i, j)) p.1) p.2)
    (v := fun x p => c x p.1 p.2) fun p => hc p.1 p.2
  simp only [Nat.card_prod, Nat.card_fin] at this
  exact this.out fun g ⟨i, j, q⟩ => .inl ⟨(i, j), q⟩
/-- The cost of computing a codeword from its coefficients. -/
theorem wordCost {w : (Fin k → Symbol h) → Fin n → Symbol h} (lin : Lin e w) {c : X → Fin k → Symbol h} (hc : HasM W c) : Cost (n * h * (k * h * 2)) W (ent fun x => w (c x)) := addCost lin.add hc
end ShannonKEM.ReedSolomon
