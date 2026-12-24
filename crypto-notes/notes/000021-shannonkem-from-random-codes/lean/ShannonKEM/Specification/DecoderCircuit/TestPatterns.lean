import ShannonKEM.Specification.DecoderCircuit.LinearMaps
/-! This file counts the test patterns on inner blocks sorted by decreasing reliability. Its main
result, `patterns2`, shows that for `L.k + e` blocks with `2 ≤ e` one list of at most
`L.pats2 (L.k + e)` patterns suffices: whenever a choice of ranks, one in each block, is covered by
a test pattern, some pattern in the list keeps exactly `L.k` blocks and names the chosen rank in
each of them. The theorem `matrix` shows that, for a code satisfying `Lin`, each set of `k` blocks
has a binary matrix that recovers the coefficients of a codeword from its symbols in those
blocks. -/
noncomputable section
namespace ShannonKEM.ReedSolomon
open Classical Counting ShannonKEM.Tables.Metrics
variable {h n k e l a c A : ℕ}
/-- The number of blocks kept at their best symbol after the first erased or altered block, plus the
value of `X` on the part of the pattern after that block. -/
def nx (X : ∀ {n : ℕ}, (Fin n → ℕ) → ℕ) : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, π => if π 0 = 1 then nx X fun i : Fin n => π i.succ else (cn fun i : Fin n => π i.succ = 1) + X fun i : Fin n => π i.succ
/-- Let `f a x n k` bound the ways to keep `k` of `n` blocks and alter `a` of them so that `X` has the
value `x`. Then `up f` does the same for `nx X` (`Counts.up`). -/
def up (f : ℕ → ℕ → ℕ → ℕ → ℕ) (a x n : ℕ) : ℕ → ℕ := n.rec (fun _ => 1) fun n go k => NoiseLaw.force k fun k => cond (a.blt k) (go (k - 1)) 0 +
  cond ((k - a).ble x) (NoiseLaw.force (x - (k - a)) fun y => f a y n k + cond (Nat.blt 0 a) (f (a - 1) y n (k - 1)) 0) 0
/-- The count for the function `X` that is always 0. -/
def f0 (a x n k : ℕ) : ℕ := cond (x.beq 0) (chF n k * chF k a) 0
/-- A bound on the number of allowed test patterns on `n` blocks: those that alter nothing, and those
within each entry of the table of budgets. -/
def Level.pats2 (L : Level) (n : ℕ) : ℕ := chF n L.k + ns (fun a => ns (fun x => ShannonKEM.NoiseLaw.force (L.budget (a + 1) x) fun c => ShannonKEM.NoiseLaw.force (ns (fun l => ways l (a + 1) (c - L.eta * l)) (L.most + 1)) fun w =>
  cond (w.beq 0) 0 (up (up f0) (a + 1) x n L.k * w)) (2 * L.k + 1)) L.k
/-- A kept block is either altered or left at its best symbol. -/
theorem Fit.idle {π : Fin n → ℕ} (f : Fit l k a c π) : k = a + cn fun i => π i = 1 := by
  rw [← f.1, ← f.2.1, cn_split _ fun i => 2 ≤ π i]
  exact congr (congrArg _ (cn_congr fun i => by omega)) (cn_congr fun i => by omega)
/-- Putting an altered block in front of a pattern adds one rank to those that `ways` counts. -/
theorem Cov.mark {p : ℕ → (Fin n → ℕ) → Prop} (g : ∀ c, Cov (A * ways l a c) (p c)) : Cov (A * ways l (a + 1) c) fun π : Fin (n + 1) → ℕ =>
    2 ≤ π 0 ∧ Nat.size (π 0 - 1) ≤ l ∧ Nat.size (π 0 - 1) ≤ c ∧ p (c - Nat.size (π 0 - 1)) fun i => π i.succ := by
  refine (Cov.ns (A := A) (f := fun j => cond (j.blt c) (2 ^ j * ways l a (c - (j + 1))) 0)
    (p := fun j (π : Fin (n + 1) → ℕ) => j < c ∧ ∃ r, r < 2 ^ j ∧ π 0 = 2 ^ j + r + 1 ∧ p (c - (j + 1)) fun i : Fin n => π i.succ) (fun j => ?_) l).mono
    (Nat.le_of_eq (congrArg _ (NoiseLaw.force_eq c fun c => Tables.Metrics.ns (fun j => cond (j.blt c) (2 ^ j * ways l a (c - (j + 1))) 0) l).symm)) fun π ⟨o, r, s, t⟩ => ?_
  · cases o : j.blt c
    · exact .none fun _ y => by rw [Nat.blt_eq.mpr y.1] at o; cases o
    · exact (Cov.rep (fun r => (g (c - (j + 1))).cons (2 ^ j + r + 1)) (2 ^ j)).mono (Nat.le_of_eq (by rw [Bool.cond_true]; ac_rfl)) fun _ y => y.2
  · have z : π 0 - 1 ≠ 0 := by omega
    have e : Nat.size (π 0 - 1) = (π 0 - 1).log2 + 1 := size_eq_log2_add_one z
    have u := Nat.log2_self_le z
    have v := Nat.lt_log2_self (n := π 0 - 1)
    rw [Nat.pow_succ] at v
    exact ⟨(π 0 - 1).log2, by omega, by omega, π 0 - 1 - 2 ^ (π 0 - 1).log2, by omega, by omega, e ▸ t⟩
theorem Cov.cond {α : Type} {p : α → Prop} {w : ℕ} (b : Bool) (g : b = true → Cov (A * w) p) : Cov (cond b A 0 * w) fun x => b = true ∧ p x := by
  cases b
  · exact .none fun _ y => nomatch y.1
  · exact (g rfl).mono (Nat.le_refl _) fun _ y => y.2
/-- At most `f a x n k * ways l a c` of the patterns with `Fit l k a c` give `X` the value `x`. -/
def Counts (l : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) (X : ∀ {n : ℕ}, (Fin n → ℕ) → ℕ) : Prop := ∀ a x c n k, Cov (f a x n k * ways l a c) fun π : Fin n → ℕ => Fit l k a c π ∧ X π = x
theorem counts0 : Counts l f0 fun _ => 0 := fun a x c n k =>
  (Cov.cond (x.beq 0) fun _ => (fits l n k a c).mono (by rw [chF_eq, chF_eq, Nat.mul_assoc]) fun _ => id).mono (Nat.le_refl _) fun _ y => ⟨y.2 ▸ rfl, y.1⟩
/-- The recursion for `up` follows the first block, which is unaltered, erased or altered. -/
theorem Counts.up {f} {X : ∀ {n : ℕ}, (Fin n → ℕ) → ℕ} (g : Counts l f X) : Counts l (up f) (nx X) := fun a x c n => by
  induction n with
  | zero => exact fun k => match a with
    | 0 => ⟨[Fin.elim0], Nat.le_refl 1, fun _ _ => List.mem_singleton.2 (funext nofun)⟩
    | _ + 1 => .none fun _ f => by have := f.1.2.1; rw [cn_nil] at this; omega
  | succ n ih =>
    intro k
    have m : Nat.blt 0 a = true → Cov (f (a - 1) (x - (k - a)) n (k - 1) * ways l a c) fun π : Fin (n + 1) → ℕ => 2 ≤ π 0 ∧ Nat.size (π 0 - 1) ≤ l ∧ Nat.size (π 0 - 1) ≤ c ∧
        Fit l (k - 1) (a - 1) (c - Nat.size (π 0 - 1)) (fun i : Fin n => π i.succ) ∧ (X fun i : Fin n => π i.succ) = x - (k - a) := fun q => match a, q with
      | a + 1, _ => Cov.mark fun c => g a _ c n (k - 1)
    refine ((Cov.cond (a.blt k) fun _ => (ih (k - 1)).cons 1).or (Cov.cond ((k - a).ble x) fun _ => (((g a (x - (k - a)) c n k).cons 0).or (Cov.cond _ m)).mono (Nat.le_of_eq (Nat.add_mul ..).symm) fun _ => id)).mono
      (Nat.le_of_eq (by simp only [ReedSolomon.up, NoiseLaw.force_eq, Nat.add_mul])) fun π ⟨f, y⟩ => ?_
    have i := f.idle
    rw [cn_succ] at i; dsimp only at y; rw [nx] at y
    by_cases q : π 0 = 1
    · rw [ite_eq_left q] at i y
      exact .inl ⟨Nat.blt_eq.mpr (by omega), q, f.tail (by simp [q]; omega) (by simp [q]) (by omega), y⟩
    rw [ite_eq_right q] at i y
    refine .inr ⟨Nat.ble_eq.mpr (by omega), ?_⟩
    by_cases o : π 0 = 0
    · exact .inl ⟨o, f.tail (by simp [o]) (by simp [o]) (by omega), by dsimp only; omega⟩
    · have r : 2 ≤ π 0 := by omega
      have u := cn_one (p := fun i => 2 ≤ π i) r
      have v := f.2.1
      have s := f.2.2.2
      rw [Fin.sum_univ_succ] at s
      exact .inr ⟨Nat.blt_eq.mpr (by omega), r, f.2.2.1 0, by omega, f.tail (by simp [o]; omega) (by simp [r]; omega) (by omega), by omega⟩
/-- The number of unaltered blocks after block `a`. -/
def aft (π : Fin n → ℕ) (a : Fin n) : ℕ := cn fun i => π i = 1 ∧ a < i
theorem aft_zero (π : Fin (n + 1) → ℕ) : (cn fun i : Fin n => π i.succ = 1) ≤ aft π 0 := cn_inj Fin.succ (fun _ _ => Fin.succ_inj.1) fun i w => ⟨w, i.succ_pos⟩
theorem aft_succ (π : Fin (n + 1) → ℕ) (a : Fin n) : aft (fun i => π i.succ) a ≤ aft π a.succ := cn_inj Fin.succ (fun _ _ => Fin.succ_inj.1) fun i w => ⟨w.1, Fin.succ_lt_succ_iff.2 w.2⟩
/-- One use of `nx` counts at most the unaltered blocks after some erased or altered block. -/
theorem nx1 : ∀ {n : ℕ} (π : Fin n → ℕ), (1 ≤ cn fun i => π i ≠ 1) → ∃ a, π a ≠ 1 ∧ nx (fun _ => 0) π ≤ aft π a
  | 0, _, q => by rw [cn_nil] at q; omega
  | n + 1, π, q => by
    rw [nx]; split
    · rw [cn_succ, ite_eq_right (· ‹_›)] at q
      exact let ⟨a, x, y⟩ := nx1 _ q; ⟨a.succ, x, Nat.le_trans y (aft_succ ..)⟩
    · exact ⟨0, ‹_›, aft_zero π⟩
/-- Two uses count at most those after each of two such blocks. This number selects the budget of a
pattern. -/
theorem nx2 : ∀ {n : ℕ} (π : Fin n → ℕ), (2 ≤ cn fun i => π i ≠ 1) → ∃ a b, a ≠ b ∧ π a ≠ 1 ∧ π b ≠ 1 ∧ nx (nx fun _ => 0) π ≤ aft π a + aft π b
  | 0, _, q => by rw [cn_nil] at q; omega
  | n + 1, π, q => by
    rw [nx]; split
    · rw [cn_succ, ite_eq_right (· ‹_›)] at q
      exact let ⟨a, b, z, x, x', y⟩ := nx2 _ q; ⟨a.succ, b.succ, mt Fin.succ_inj.1 z, x, x', Nat.le_trans y (Nat.add_le_add (aft_succ ..) (aft_succ ..))⟩
    · rw [cn_succ, ite_eq_left ‹_›] at q
      exact let ⟨b, x, y⟩ := nx1 (fun i : Fin n => π i.succ) (Nat.le_of_succ_le_succ q); ⟨0, b.succ, (Fin.succ_ne_zero b).symm, ‹_›, x, Nat.add_le_add (aft_zero π) (Nat.le_trans y (aft_succ ..))⟩
/-- Whether a polynomial is covered does not depend on the order of the blocks. -/
theorem Level.Covered.perm {L : Level} {I S : Fin n → ℕ} (t : L.Covered I S) {σ : Fin n → Fin n} (inj : ∀ p q, σ p = σ q → p = q) : L.Covered (fun p => I (σ p)) fun p => S (σ p) := by
  obtain ⟨τ, hτ⟩ := axiomOfChoice (Finite.surjective_of_injective (f := σ) inj)
  have c (p : Fin n → Prop) : Nat.card {i // p (σ i)} = Nat.card {i // p i} := (cn_bij σ τ (fun i => inj _ _ (hτ _)) hτ p).symm
  rw [Level.covered_iff] at t ⊢
  obtain ⟨E, x, y⟩ := t
  refine ⟨fun p => E (σ p), (c fun i => ¬ E i).trans x, y.imp (fun z i => z _) fun ⟨l, l1, l2, l3⟩ => ⟨l, l1, fun i => l2 _, fun a b v w a1 b1 z => ?_⟩⟩
  rw [c fun i => (¬ E i ∧ I i = 0) ∧ S i ≤ S (σ a), c fun i => (¬ E i ∧ I i = 0) ∧ S i ≤ S (σ b)] at z
  rw [c fun i => ¬ E i ∧ I i ≠ 0]
  refine Nat.le_trans (Nat.le_of_eq (congrArg (· + _) ?_)) (l3 _ _ v (mt (inj _ _) w) a1 b1 z)
  exact (Function.Injective.bijective_of_finite inj).sum_comp fun i => if E i then 0 else (I i).size
/-- One list of at most `L.pats2` patterns, applied to the blocks in decreasing order of reliability,
yields every covered polynomial. -/
theorem patterns2 (L : Level) (e : ℕ) (he : 2 ≤ e) : ∃ P : List (Fin (L.k + e) → ℕ), P.length ≤ L.pats2 (L.k + e) ∧ ∀ (I S : Fin (L.k + e) → ℕ) (σ : Fin (L.k + e) → Fin (L.k + e)),
    (∀ p q, σ p = σ q → p = q) → (∀ p q, p < q → S (σ q) ≤ S (σ p)) → L.Covered I S → ∃ π ∈ P, (cn fun p => π p ≠ 0) = L.k ∧ ∀ p, π p ≠ 0 → π p = I (σ p) + 1 ∧ I (σ p) < 2 ^ L.most := by
  obtain ⟨P, a, b⟩ := (fits 0 (L.k + e) L.k 0 0).or (Cov.ns (A := 1) (fun a => Cov.ns (A := 1) (f := fun x => ShannonKEM.NoiseLaw.force (L.budget (a + 1) x) fun c => ShannonKEM.NoiseLaw.force (ns (fun l => ways l (a + 1) (c - L.eta * l)) (L.most + 1)) fun w =>
    cond (w.beq 0) 0 (up (up f0) (a + 1) x (L.k + e) L.k * w)) (fun x => (Cov.ns (fun l => (counts0 (l := l)).up.up (a + 1) x (L.budget (a + 1) x - L.eta * l) (L.k + e) L.k) (L.most + 1)).mono
      (by simp only [ShannonKEM.NoiseLaw.force_eq, Nat.one_mul]; generalize ns _ _ = w; cases w <;> exact Nat.le_refl _) fun _ => id) (2 * L.k + 1)) L.k)
  refine ⟨P, Nat.le_trans a (Nat.le_of_eq ?_), fun I S σ inj fall t => ?_⟩
  · rw [Level.pats2, chF_eq, Nat.choose_zero_right, Nat.one_mul (ns _ _)]; exact congrArg (· + _) (Nat.mul_one _)
  have t := t.perm inj
  generalize hI : (fun p => I (σ p)) = I' at t
  generalize hS : (fun p => S (σ p)) = S' at t
  simp only [show ∀ p, I (σ p) = I' p from congrFun hI]
  simp only [show ∀ p, S (σ p) = S' p from congrFun hS] at fall
  obtain ⟨E, c, d⟩ := (L.covered_iff ..).1 t
  have k : (cn fun i => (if E i then 0 else I' i + 1) ≠ 0) = L.k := (cn_congr fun i => by by_cases o : E i <;> simp [o]).trans c
  have t : (cn fun i => 2 ≤ if E i then 0 else I' i + 1) = cn fun i => ¬ E i ∧ I' i ≠ 0 := cn_congr fun i => by by_cases o : E i <;> simp [o]; omega
  have s (i) : Nat.size ((if E i then 0 else I' i + 1) - 1) = if E i then 0 else Nat.size (I' i) := by split <;> simp
  by_cases z : ∀ i, ¬ E i → I' i = 0
  · have s0 (i) : Nat.size ((if E i then 0 else I' i + 1) - 1) = 0 := by by_cases o : E i <;> simp [o, z]
    refine ⟨fun i => if E i then 0 else I' i + 1, b _ (.inl ⟨k, t.trans (Nat.eq_zero_of_not_pos fun o => let ⟨i, x, y⟩ := some_of o; y (z i x)), fun i => Nat.le_of_eq (s0 i), Nat.le_of_eq (Fintype.sum_eq_zero _ s0)⟩), k, fun i o => ?_⟩
    have x : ¬ E i := fun x => o (ite_eq_left x)
    exact ⟨ite_eq_right x, z i x ▸ Nat.two_pow_pos _⟩
  obtain ⟨l, l1, l2, l3⟩ := d.resolve_left z
  obtain ⟨i, z⟩ := Classical.not_forall.1 z
  have p := cn_one (p := fun i => ¬ E i ∧ I' i ≠ 0) (Classical.not_imp.1 z)
  have q : (cn fun i => ¬ E i ∧ I' i ≠ 0) ≤ L.k := Nat.le_trans (cn_inj (q := fun i => ¬ E i) id (fun _ _ => id) fun _ => And.left) (Nat.le_of_eq c)
  have r : 2 ≤ cn E := by have := (cn_not E).symm.trans c; rw [Nat.card_fin] at this; omega
  have one (i) : (if E i then 0 else I' i + 1) = 1 ↔ ¬ E i ∧ I' i = 0 := by by_cases o : E i <;> simp [o]
  obtain ⟨u, v, v0, u1, v1, y⟩ := nx2 (fun i => if E i then 0 else I' i + 1) (Nat.le_trans r (cn_inj id (fun _ _ => id) fun i o w => ((one i).1 w).1 o))
  have mk (u) (o : (if E u then 0 else I' u + 1) ≠ 1) : E u ∨ I' u ≠ 0 := byContradiction fun w => o ((one u).2 ⟨fun a => w (.inl a), byContradiction fun a => w (.inr a)⟩)
  have af (u) : aft (fun i => if E i then 0 else I' i + 1) u ≤ Nat.card {i // (¬ E i ∧ I' i = 0) ∧ S' i ≤ S' u} := cn_inj id (fun _ _ => id) fun i w => ⟨(one i).1 w.1, fall _ _ w.2⟩
  have ak (u) : aft (fun i => if E i then 0 else I' i + 1) u ≤ L.k := Nat.le_trans (cn_inj (q := fun i => ¬ E i) id (fun _ _ => id) fun i w => ((one i).1 w.1).1) (Nat.le_of_eq c)
  have x := l3 u v _ v0 (mk u u1) (mk v v1) (Nat.le_trans y (Nat.add_le_add (af u) (af v)))
  obtain ⟨a, ha⟩ : ∃ a, (cn fun i => ¬ E i ∧ I' i ≠ 0) = a + 1 := ⟨_, (Nat.sub_add_cancel p).symm⟩
  rw [show Nat.card _ = _ from ha] at x
  refine ⟨fun i => if E i then 0 else I' i + 1, b _ (.inr ⟨a, by omega, _, Nat.lt_succ_of_le (Nat.le_trans y (by have := ak u; have := ak v; omega)), l, by omega,
    ⟨k, t.trans ha, fun i => by rw [s]; split; exact Nat.zero_le _; exact l2 i ‹_›, by simp only [s]; exact Nat.le_sub_of_add_le x⟩, rfl⟩), k, fun i o => ?_⟩
  have x : ¬ E i := fun x => o (ite_eq_left x)
  exact ⟨ite_eq_right x, Nat.size_le.1 ((l2 i x).trans l1)⟩
/-- Interpolation is linear: each set `K` of `k` blocks has a binary matrix that recovers the
coefficients from the symbols in these blocks. -/
theorem matrix {w : (Fin k → Symbol h) → Fin (k + e) → Symbol h} (lin : Lin e w) : ∃ A : (Fin (k + e) → Bit) → Table (Fin k × Fin h) (Fin (k + e) × Fin h), ∀ K, (cn fun i => K i = 1) = k →
    ∀ (v : Fin (k + e) → Symbol h) c0, (∀ i, K i = 1 → v i = w c0 i) → ∀ j, A K j ⬝ᵥ (fun q => v q.1 q.2) = c0 j.1 j.2 := by
  have interpolate (K : Fin (k + e) → Bit) (kept : (cn fun i => K i = 1) = k) (j : Fin k × Fin h) :
      ∃ y : Fin (k + e) × Fin h → Bit, ∀ (v : Fin (k + e) → Symbol h) c,
        (∀ i, K i = 1 → v i = w c i) → y ⬝ᵥ (fun q => v q.1 q.2) = c j.1 j.2 := by
    -- The symbols in the kept blocks are an injective linear function of the coefficients.
    let symbols := (AddMonoidHom.mk' (fun c (i : {i // K i = 1}) => w c i)
      fun c c' => funext fun i => lin.add c c' i).toZModLinearMap 2
    obtain ⟨g, inverse⟩ := symbols.exists_leftInverse_of_injective <| LinearMap.ker_eq_bot'.2
      fun c zero => lin.far c <| (cn_inj (q := fun i => ¬ K i = 1) id (fun _ _ => id)
        fun i ne one => ne (congrFun zero ⟨i, one⟩)).trans (by rw [cn_not, Nat.card_fin]; omega)
    obtain ⟨y, hy⟩ := exists_dotProduct_eq
      (fun u : Fin (k + e) × Fin h → Bit => g (fun i t => u (i, t)) j.1 j.2)
      fun a b => congrFun₂ (g.map_add (fun i t => a (i, t)) fun i t => b (i, t)) j.1 j.2
    refine ⟨y, fun v c agree => (hy _).trans ?_⟩
    have recovered : (g fun i => v i) = c :=
      (congrArg g (funext fun i => agree i i.2)).trans (LinearMap.congr_fun inverse c)
    exact congrFun₂ recovered j.1 j.2
  choose! A hA using interpolate
  exact ⟨A, fun K kept v c agree j => hA K kept j v c agree⟩
end ShannonKEM.ReedSolomon
