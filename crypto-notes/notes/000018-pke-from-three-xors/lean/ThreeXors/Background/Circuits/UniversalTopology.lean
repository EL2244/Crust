import ThreeXors.ThreeObjects.HintProblem.PlantedLabelsAndChains

/-! # Descriptions of circuits

Definition 12.10. A description fills in the truth tables of one fixed graph, the universal topology. There, each wire i
after the inputs is computed by a chain of gates (i, 0), …, (i, i − 1) that reads all earlier wires in turn. So every
string of the right length describes a circuit.

A chain can compute any function of two earlier wires (`chain_opGates`), the first W wires cost W² evaluations of gates
(`hasCirc_chain`), and running a description evaluates the chains of its truth tables (`run_eq_chainVal`). -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

section Chain
variable {V V' : Type} {n : ℕ} (start : V) (gate : ℕ → ℕ → V → V → V) (x : Fin n → V)

/-- The value on the chain of the wire i after its first k gates, the paper's v_{i,k}. -/
def link (i k : ℕ) : V := Fin.foldl k (fun v j => gate i j v (chain start gate x j)) start

@[simp] theorem link_zero (i : ℕ) : link start gate x i 0 = start := Fin.foldl_zero ..

/-- The gate k of a chain combines the value so far with the wire k. -/
theorem link_succ (i k : ℕ) :
    link start gate x i (k + 1) = gate i k (link start gate x i k) (chain start gate x k) := Fin.foldl_succ_last ..

/-- The first n wires carry the input. -/
theorem chain_of_lt {i : ℕ} (h : i < n) : chain start gate x i = x ⟨i, h⟩ := by rw [chain, dite_eq_left h]

/-- Every later wire carries the value at the end of its chain. -/
theorem chain_of_le {i : ℕ} (h : n ≤ i) : chain start gate x i = link start gate x i i := by
  rw [chain, dite_eq_right (not_lt.2 h), link]

variable {start gate x} in
/-- Induction over the chains below W, with P a property of wires and Q a property of links. -/
theorem chain_induction {W : ℕ} {P : ℕ → V → Prop} {Q : ℕ → ℕ → V → Prop} (input : ∀ a : Fin n, P a (x a))
    (first : ∀ i < W, n ≤ i → Q i 0 start)
    (step : ∀ i < W, n ≤ i → ∀ j < i, ∀ a b, Q i j a → P j b → Q i (j + 1) (gate i j a b))
    (last : ∀ i, n ≤ i → ∀ a, Q i i a → P i a) : ∀ i < W, P i (chain start gate x i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases lt_or_ge i n with hn | hn
    · exact chain_of_lt start gate x hn ▸ input ⟨i, hn⟩
    have links : ∀ k ≤ i, Q i k (link start gate x i k) := fun k hk => by
      induction k with
      | zero => exact link_zero start gate x i ▸ first i hi hn
      | succ k ihk => exact link_succ start gate x i k ▸ step i hi hn k hk _ _ (ihk (by omega)) (ih k hk (by omega))
    exact chain_of_le start gate x hn ▸ last i hn _ (links i le_rfl)

variable {gate} in
/-- A map commuting with the gates also commutes with the chains. Taking the identity map shows that only
the gates below W matter. -/
theorem chain_map (φ : V → V') {gate' : ℕ → ℕ → V' → V' → V'} {W : ℕ}
    (h : ∀ i < W, n ≤ i → ∀ j < i, ∀ a b, φ (gate i j a b) = gate' i j (φ a) (φ b)) :
    ∀ i < W, φ (chain start gate x i) = chain (φ start) gate' (fun a => φ (x a)) i :=
  chain_induction (P := fun i v => φ v = chain (φ start) gate' (fun a => φ (x a)) i)
    (Q := fun i k v => φ v = link (φ start) gate' (fun a => φ (x a)) i k) (fun a => by rw [chain_of_lt _ _ _ a.2])
    (fun _ _ _ => (link_zero ..).symm) (fun i hi hn j hj a b ha hb => by rw [link_succ, h i hi hn j hj, ha, hb])
    fun _ hn _ ha => ha.trans (chain_of_le _ _ _ hn).symm

variable {gate} in
/-- The first W wires depend only on the gates of their own chains. -/
theorem chain_congr {gate' : ℕ → ℕ → V → V → V} {W : ℕ} (h : ∀ i < W, n ≤ i → ∀ j < i, gate i j = gate' i j) :
    ∀ i < W, chain start gate x i = chain start gate' x i :=
  chain_map start x id fun i hi hn j hj a b => by simp [h i hi hn j hj]

/-- The wires of the library's descriptions are the chains that start from 0. -/
theorem wire_eq_chain [Zero V] (i : ℕ) : Notions.wire gate x i = chain 0 gate x i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [Notions.wire, chain]
    split_ifs
    · rfl
    · simp only [ih _ (Fin.is_lt _)]

variable {start gate x} in
/-- A chain whose gates are all the constant b has value b. -/
theorem chain_const {b : V} {i : ℕ} (hi : n ≤ i) (h0 : 0 < i) (h : gate i = fun _ _ _ => b) :
    chain start gate x i = b := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h0.ne'
  rw [chain_of_le _ _ _ hi, link_succ, h]

end Chain

/-- The gates of a chain that computes φ of the wires p and q. It loads the earlier of the two wires, applies φ on
reaching the later one, and otherwise keeps its value. -/
def opGates (φ : F2 → F2 → F2) (p q j : ℕ) (a b : F2) : F2 :=
  if j = max p q then (if p = q then φ b b else if p < q then φ a b else φ b a) else if j = min p q then b else a

/-- A chain with these gates does compute φ of the wires p and q. -/
theorem chain_opGates {n i p q : ℕ} {gate : ℕ → ℕ → F2 → F2 → F2} {x : Fin n → F2} {φ : F2 → F2 → F2} (hi : n ≤ i)
    (hp : p < i) (hq : q < i) (h : gate i = opGates φ p q) :
    chain 0 gate x i = φ (chain 0 gate x p) (chain 0 gate x q) := by
  have key (k : ℕ) : link 0 gate x i k = if max p q < k then φ (chain 0 gate x p) (chain 0 gate x q)
      else if min p q < k then chain 0 gate x (min p q) else 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [link_succ, ih, h, opGates]
      grind
  rw [chain_of_le _ _ _ hi, key, ite_eq_left (max_lt hp hq)]

/-- If each gate has a circuit of size t, then the first W wires together have a circuit of size W²t. This is the count
in Lemma 12.11(a). -/
theorem hasCirc_chain {α V : Type} [Bits α] [Bits V] {n t : ℕ} (W : ℕ) {start : α → V}
    {gate : α → ℕ → ℕ → V → V → V} {x : α → Fin n → V} (hs : IsProj start) (hx : IsProj x)
    (hg : ∀ i j, HasCirc (fun p : α × V × V => gate p.1 i j p.2.1 p.2.2) t) :
    HasCirc (fun a (i : Fin W) => chain (start a) (gate a) (x a) i) (W ^ 2 * t) := by
  -- Given values for all wires, `st i k` runs the first k gates of the chain i, and `step i` computes the wire i.
  let st (i : Fin W) (k : ℕ) (p : α × (Fin W → V)) : V :=
    Nat.rec (start p.1) (fun k v => if h : k < i then gate p.1 i k v (p.2 ⟨k, h.trans i.2⟩) else v) k
  let step (i : Fin W) (p : α × (Fin W → V)) : V := if h : i < n then x p.1 ⟨i, h⟩ else st i i p
  refine (HasCirc.rank (s := W * t) Fin.val (step := step) (fun i => ?_) (fun i a w w' h => ?_) fun a i => ?_).mono
    (by simp [pow_two, mul_assoc])
  -- A wire costs at most W gates of size t.
  · by_cases hn : (i : ℕ) < n
    · simpa only [step, dite_eq_left hn] using (((IsProj.apply _).comp hx).comp IsProj.id.fst).hasCirc
    · simp only [step, dite_eq_right hn]
      refine (HasCirc.iterate (t := 0) (s := t) (st := st i) (step := fun k q =>
        if h : k < i then gate q.1.1 i k q.2 (q.1.2 ⟨k, h.trans i.2⟩) else q.2) (hs.comp IsProj.id.fst).hasCirc
        (fun k hk => ?_) fun _ _ _ => rfl).mono (by simpa using Nat.mul_le_mul_right t i.2.le)
      simp only [dite_eq_left hk]
      exact (hg i k).comp_proj (f := fun q : (α × (Fin W → V)) × V => (q.1.1, q.2, q.1.2 ⟨k, hk.trans i.2⟩))
        (by fun_prop)
  -- It reads only earlier wires.
  · have (k : ℕ) : st i k (a, w) = st i k (a, w') := by
      induction k with
      | zero => rfl
      | succ k ih =>
        change (if h : k < i then _ else st i k _) = if h : k < i then _ else st i k _
        split_ifs with hk
        · exact congrArg₂ (gate a i k) ih (h ⟨k, hk.trans i.2⟩ hk)
        · exact ih
    simp only [step, this]
  -- Given the true values of these, it computes its own.
  · simp only [step]
    split_ifs with hn
    · exact chain_of_lt _ _ _ hn
    · rw [chain_of_le _ _ _ (not_lt.1 hn)]
      have (k : ℕ) (hk : k ≤ i) :
          link (start a) (gate a) (x a) i k = st i k (a, fun j => chain (start a) (gate a) (x a) j) := by
        induction k with
        | zero => exact link_zero ..
        | succ k ih =>
          rw [link_succ, ih (by omega)]
          simp only [st, dite_eq_left (show k < i from hk)]
      exact this i le_rfl

/-! ## Positions in strings -/

theorem nth_eq {k q : ℕ} (x : Fin k → F2) (p : Fin k) (h : q = p) : Notions.Bits.nth x q = x p :=
  h ▸ dite_eq_left p.2

@[fun_prop] theorem isProj_nth {α : Type} [Bits α] {k : ℕ} {f : α → Fin k → F2} (h : IsProj f) (q : ℕ) :
    IsProj fun a => Notions.Bits.nth (f a) q := by
  unfold Notions.Bits.nth
  split_ifs
  exacts [(IsProj.apply _).comp h, .const _]

/-- In a string of k blocks of l bits, bit j of block a is at the position al + j. -/
theorem nth_finProd {k l : ℕ} (y : Fin (k * l) → F2) (a : Fin k) (j : Fin l) :
    Notions.Bits.nth y (a * l + j) = y (finProdFinEquiv (a, j)) := nth_eq y _ (by simp [mul_comm, add_comm])

/-- Every entry of a truth table has its position within the 4W² bits of the description. -/
theorem row_lt {W i j : ℕ} (hi : i < W) (hj : j < W) (a b : F2) : Notions.row W i j a b < 4 * W ^ 2 := by
  have := a.val_lt; have := b.val_lt
  have : W * i + j + 1 ≤ W ^ 2 := by nlinarith
  unfold Notions.row; omega

/-- The position, in a description, of the entry (a, b) of the truth table of the gate (i, j). -/
noncomputable def rowEquiv (W : ℕ) : Row W ≃ Fin (4 * W ^ 2) :=
  .ofBijective (fun r => ⟨Notions.row W r.1 r.2.1 r.2.2.1 r.2.2.2, row_lt r.1.2 r.2.1.2 _ _⟩) <| by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp; ring⟩
    rintro ⟨i, j, a, b⟩ ⟨i', j', a', b'⟩ h
    have h : Notions.row W i j a b = Notions.row W i' j' a' b' := congrArg Fin.val h
    have := a.val_lt; have := b.val_lt; have := a'.val_lt; have := b'.val_lt
    unfold Notions.row at h
    have h1 : j + W * i = j' + W * i' := by omega
    have h2 : (i, j) = (i', j') := finProdFinEquiv.injective (Fin.ext h1)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    rw [ZMod.val_injective 2 (by omega : a.val = a'.val), ZMod.val_injective 2 (by omega : b.val = b'.val)]

/-- The outputs of a description are its last m wires. -/
theorem run_eq_chainVal {n s m : ℕ} (c : Notions.Description n s m) (x : Fin n → F2) (o : Fin m) :
    c.run x o = chainVal (fun r => c (rowEquiv _ r)) x (n + s + o) := by
  rw [Notions.Description.run, wire_eq_chain]
  refine chain_congr _ _ (W := n + s + m) (fun i hi _ j hj => funext₂ fun a b => ?_) _ (by omega)
  rw [dite_eq_left ⟨hi, hj.trans hi⟩]
  exact nth_eq c _ rfl

/-- The description listing the tables of given gates computes the chains of these gates. -/
theorem run_tables {n s m : ℕ} (gate : ℕ → ℕ → F2 → F2 → F2) (x : Fin n → F2) (o : Fin m) :
    Notions.Description.run (s := s) (fun t => let r := (rowEquiv _).symm t; gate r.1 r.2.1 r.2.2.1 r.2.2.2) x o =
      chain 0 gate x (n + s + o) := by
  rw [run_eq_chainVal]
  exact chain_congr 0 x (W := n + s + m) (fun i hi _ j hj => funext₂ fun a b => by simp [hi, hj.trans hi]) _ (by omega)

end Pke.Kdm
