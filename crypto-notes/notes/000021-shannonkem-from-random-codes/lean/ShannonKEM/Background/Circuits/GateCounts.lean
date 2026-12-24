import ShannonKEM.Background.TailBounds
/-! This file defines `Cost n W T`, which says that the wires `T` can be computed from the wires `W`
and constants with at most `n` two-input gates, and proves rules for combining such gate counts. The
predicate `Val` adds oracle queries and a success probability, and `Val.top` turns it into an
`OracleCircuit` on the input wires alone, at the cost of two more gates. -/
noncomputable section
namespace ShannonKEM
open Classical Sum
/-- A set of wires. A wire is given by its value, as a function of the input `X`. -/
abbrev Wires (X : Type) : Type := (X → Bit) → Prop
variable {X Y ι κ μ : Type} {n m : ℕ} {W W' T U : Wires X} {g h k : X → Bit}
/-- The bit `g` is available: it is one of the wires `W`, or a constant. -/
def Has (W : Wires X) (g : X → Bit) : Prop := W g ∨ ∃ c, g = fun _ => c
/-- `Cost n W T` says that at most `n` two-input gates compute all the wires `T` from the wires `W`
and constants. -/
inductive Cost {X : Type} : ℕ → Wires X → Wires X → Prop
  | done {n : ℕ} {W T : Wires X} : (∀ g, T g → Has W g) → Cost n W T
  | gate {n : ℕ} {W T : Wires X} (op : Bit → Bit → Bit) (g h : X → Bit) : Has W g → Has W h → Cost n (fun w => W w ∨ w = fun x => op (g x) (h x)) T → Cost (n + 1) W T
/-- The wires of a vector, one for each entry. -/
def vec (v : X → ι → Bit) : Wires X := fun g => ∃ i, g = fun x => v x i
/-- The wires of a table, one for each entry. -/
def ent (M : X → Table ι κ) : Wires X := fun g => ∃ i j, g = fun x => M x i j
/-- The union of two sets of wires. -/
def both (V W : Wires X) : Wires X := fun g => V g ∨ W g

theorem Has.const (c : Bit) : Has W fun _ => c := .inr ⟨c, rfl⟩
theorem Has.up (q : Has W g) (s : ∀ g, W g → Has W' g) : Has W' g := q.elim (s g) .inr
/-- A circuit still works when its input is a function `φ` of another input. -/
theorem Cost.pull (φ : Y → X) (c : Cost n W T) : ∀ {V U : Wires Y}, (∀ g, W g → Has V fun y => g (φ y)) →
    (∀ w, U w → ∃ g, T g ∧ w = fun y => g (φ y)) → Cost n V U := by
  have key : ∀ {W : Wires X} {V : Wires Y} {g}, (∀ g, W g → Has V fun y => g (φ y)) → Has W g → Has V fun y => g (φ y) :=
    fun s q => q.elim (s _) fun ⟨c, e⟩ => .inr ⟨c, by rw [e]⟩
  induction c with
  | done q => intro V U s t; exact .done fun w hw => by obtain ⟨g, hg, rfl⟩ := t w hw; exact key s (q g hg)
  | gate op g h hg hh _ ih =>
    intro V U s t
    refine .gate op _ _ (key s hg) (key s hh) (ih (fun w hw => ?_) t)
    rcases hw with q | rfl
    · exact (s w q).up fun _ q => .inl (.inl q)
    · exact .inl (.inr rfl)
/-- A circuit can run wherever its input wires are available. -/
theorem Cost.mono (c : Cost n W T) (s : ∀ g, W g → Has W' g) : Cost n W' T := c.pull id s fun w q => ⟨w, q, rfl⟩
theorem Cost.le (c : Cost n W T) : ∀ {m}, n ≤ m → Cost m W T := by
  induction c with
  | done q => exact fun _ => .done q
  | gate op g h hg hh _ ih =>
    intro m l
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact .gate op g h hg hh (ih (by omega))
/-- Compute `T`, and go on from any wires on which the old ones and `T` are available. The costs add
up. -/
theorem Cost.bind (c : Cost n W T) : (∀ V : Wires X, (∀ {g}, Has W g → Has V g) → (∀ g, T g → Has V g) → Cost m V U) → Cost (n + m) W U := by
  induction c with
  | done q => exact fun k => (k _ id q).le (by omega)
  | gate op g h hg hh _ ih =>
    intro k
    rw [Nat.add_right_comm]
    exact .gate op g h hg hh (ih fun V up t => k V (fun q => up (q.up fun _ q => .inl (.inl q))) t)
/-- Selecting outputs, and adding constant ones, is free. -/
theorem Cost.out (c : Cost n W T) (s : ∀ g, U g → Has T g) : Cost n W U :=
  c.bind (m := 0) fun _ _ t => .done fun g q => (s g q).up t
/-- Two circuits side by side. -/
theorem Cost.both (c : Cost n W T) (d : Cost m W U) : Cost (n + m) W (both T U) :=
  c.bind fun _ up t => (d.mono fun _ q => up (.inl q)).bind (m := 0) fun _ up' u => .done fun g q => q.elim (fun q => up' (t g q)) (u g)
/-- One circuit for each entry of a list. -/
theorem Cost.list (T : ι → Wires X) (l : List ι) (c : ∀ i, Cost n W (T i)) : Cost (l.length * n) W fun g => ∃ i ∈ l, T i g := by
  induction l with
  | nil => exact .done fun g ⟨_, q, _⟩ => nomatch q
  | cons a l ih =>
    rw [List.length_cons, Nat.succ_mul]
    exact (ih.both (c a)).out fun g ⟨i, q, t⟩ => .inl ((List.mem_cons.1 q).elim (fun e => .inr (e ▸ t)) fun q => .inl ⟨i, q, t⟩)
/-- One circuit for each index. -/
theorem Cost.all [Fintype ι] (T : ι → Wires X) (c : ∀ i, Cost n W (T i)) : Cost (Nat.card ι * n) W fun g => ∃ i, T i g := by
  rw [← length_elements]
  exact (Cost.list T (elements ι) c).out fun _ ⟨i, t⟩ => .inl ⟨i, enum_spec.2 i, t⟩

/-- `C1 n W g` says that the single output wire `g` can be computed from the wires `W` and constants
with at most `n` gates. -/
def C1 (n : ℕ) (W : Wires X) (g : X → Bit) : Prop := Cost n W (· = g)
theorem Has.c1 (q : Has W g) : C1 n W g := .done fun _ e => e ▸ q
theorem C1.congr (c : C1 n W g) (e : ∀ x, g x = h x) : C1 n W h := funext e ▸ c
theorem C1.le (c : C1 n W g) (l : n ≤ m) : C1 m W g := Cost.le c l
/-- One more gate combines two bits. -/
theorem C1.op (op : Bit → Bit → Bit) (c : C1 n W g) (d : C1 m W h) : C1 (n + m + 1) W fun x => op (g x) (h x) :=
  (Cost.both c d).bind fun _ _ t => .gate op g h (t _ (.inl rfl)) (t _ (.inr rfl)) (.done fun _ e => .inl (.inr e))
/-- One more gate applies any function to a bit. -/
theorem C1.un (op : Bit → Bit) (c : C1 n W g) : C1 (n + 1) W fun x => op (g x) :=
  Cost.bind c fun _ _ t => .gate (fun a _ => op a) g g (t _ rfl) (t _ rfl) (.done fun _ e => .inl (.inr e))
theorem Has.op (op : Bit → Bit → Bit) (c : Has W g) (d : Has W h) : C1 1 W fun x => op (g x) (h x) := C1.op (n := 0) (m := 0) op c.c1 d.c1
/-- Combining a list of bits takes one more gate for each. -/
theorem C1.fold (op : Bit → Bit → Bit) (c0 : Bit) (v : ι → X → Bit) (c : ∀ i, C1 n W (v i)) (l : List ι) :
    C1 (l.length * (n + 1)) W fun x => (l.map fun i => v i x).foldr op c0 := by
  induction l with
  | nil => exact (Has.const c0).c1
  | cons a l ih => exact ((c a).op op ih).le (by rw [List.length_cons, Nat.succ_mul]; omega)
/-- Every entry of the vector `v` is available. -/
def HasV (W : Wires X) (v : X → ι → Bit) : Prop := ∀ i, Has W fun x => v x i
/-- Every entry of the table `M` is available. -/
def HasM (W : Wires X) (M : X → Table ι κ) : Prop := ∀ i j, Has W fun x => M x i j
theorem hasV {v : X → ι → Bit} (t : ∀ g, vec v g → Has W g) : HasV W v := fun i => t _ ⟨i, rfl⟩
theorem hasM {M : X → Table ι κ} (t : ∀ g, ent M g → Has W g) : HasM W M := fun i j => t _ ⟨i, j, rfl⟩
theorem HasM.ent {M : X → Table ι κ} (t : HasM W M) : ∀ g, ent M g → Has W g := fun _ ⟨i, j, e⟩ => e ▸ t i j
theorem HasV.vec {v : X → ι → Bit} (t : HasV W v) : ∀ g, vec v g → Has W g := fun _ ⟨i, e⟩ => e ▸ t i
theorem HasM.up {M : X → Table ι κ} (t : HasM W M) (up : ∀ {g}, Has W g → Has W' g) : HasM W' M := fun i j => up (t i j)
/-- Compute a vector entry by entry. -/
theorem Cost.vec [Fintype ι] {v : X → ι → Bit} (c : ∀ i, C1 n W fun x => v x i) : Cost (Nat.card ι * n) W (vec v) := Cost.all _ c
/-- Compute a table entry by entry. -/
theorem Cost.ent [Fintype ι] [Fintype κ] {M : X → Table ι κ} (c : ∀ i j, C1 n W fun x => M x i j) : Cost (Nat.card ι * (Nat.card κ * n)) W (ent M) :=
  Cost.all _ fun i => Cost.all _ (c i)

variable {p q : X → Prop}
/-- The truth value of `p`, as a bit. -/
def bit (p : Prop) : Bit := if p then 1 else 0
theorem bit_one {p : Prop} : bit p = 1 ↔ p := by unfold bit; split <;> simp [*]
theorem bit_congr {p q : Prop} (e : p ↔ q) : (bit p : Bit) = bit q := by rw [propext e]
/-- At most `n` gates decide the condition `p`. -/
abbrev B1 (n : ℕ) (W : Wires X) (p : X → Prop) : Prop := C1 n W fun x => bit (p x)
theorem B1.congr (c : B1 n W p) (e : ∀ x, p x ↔ q x) : B1 n W q := C1.congr c fun x => bit_congr (e x)
/-- Any connective of two conditions takes one more gate. -/
theorem B1.op (φ : Prop → Prop → Prop) (c : B1 n W p) (d : B1 m W q) : B1 (n + m + 1) W fun x => φ (p x) (q x) :=
  (C1.op (fun a b => bit (φ (a = 1) (b = 1))) c d).congr fun x => by simp only [bit_one]
theorem B1.not (c : B1 n W p) : B1 (n + 1) W fun x => ¬ p x :=
  (C1.un (fun a => bit (¬ a = 1)) c).congr fun x => by simp only [bit_one]
/-- A sum of bits takes one more gate for each term. -/
theorem C1.sum [Fintype ι] (v : ι → X → Bit) (c : ∀ i, C1 n W (v i)) : C1 (Nat.card ι * (n + 1)) W fun x => ∑ i, v i x := by
  rw [← length_elements]
  exact (C1.fold (· + ·) 0 v c _).congr fun x => Finset.sum_map_toList .univ fun i => v i x
/-- A conjunction takes one more gate for each condition. -/
theorem B1.all [Fintype ι] (v : ι → X → Prop) (c : ∀ i, B1 n W (v i)) : B1 (Nat.card ι * (n + 1)) W fun x => ∀ i, v i x := by
  have key : ∀ l : List ι, B1 (l.length * (n + 1)) W fun x => ∀ i ∈ l, v i x := fun l => by
    induction l with
    | nil => exact B1.congr (p := fun _ => True) (Has.const _).c1 fun x => by simp
    | cons a l ih => exact C1.le (((c a).op And ih).congr fun x => by simp) (by rw [List.length_cons, Nat.succ_mul]; omega)
  rw [← length_elements]
  exact (key (elements ι)).congr fun x => ⟨fun h i => h i (enum_spec.2 i), fun h i _ => h i⟩
/-- A disjunction takes one more gate for each condition. -/
theorem B1.any [Fintype ι] (v : ι → X → Prop) (c : ∀ i, B1 n W (v i)) : B1 (Nat.card ι * (n + 1)) W fun x => ∃ i, v i x := by
  have key : ∀ l : List ι, B1 (l.length * (n + 1)) W fun x => ∃ i ∈ l, v i x := fun l => by
    induction l with
    | nil => exact B1.congr (p := fun _ => False) (Has.const _).c1 fun x => by simp
    | cons a l ih => exact C1.le (((c a).op Or ih).congr fun x => by simp) (by rw [List.length_cons, Nat.succ_mul]; omega)
  rw [← length_elements]
  exact (key (elements ι)).congr fun x => ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, enum_spec.2 i, h⟩⟩
/-- Three gates choose between two bits, according to an available bit `k`. -/
theorem C1.mux (φ : Bit → Prop) (s : Has W k) (c : C1 n W g) (d : C1 m W h) : C1 (n + m + 3) W fun x => if φ (k x) then g x else h x :=
  C1.le ((C1.op (· + ·) (C1.op (n := 0) (fun s a => if φ s then a else 0) s.c1 c) (C1.op (n := 0) (fun s a => if φ s then 0 else a) s.c1 d)).congr
    fun x => by split <;> simp) (by omega)
/-- An inner product takes two gates for each position. -/
theorem C1.dot [Fintype κ] {x y : X → κ → Bit} (hx : HasV W x) (hy : HasV W y) : C1 (Nat.card κ * 2) W fun z => x z ⬝ᵥ y z :=
  C1.sum _ fun j => (hx j).op (· * ·) (hy j)


/-! We now pass to circuits with an oracle `bx`, each query to which costs `t`. `Val bx t c W y r`
says that, from the wires `W` and constants, some such circuit of cost at most `c` outputs `y` with
probability at least `r`. -/
variable {B Ω Θ J : Type} {bx : Ω → (B → Bit) → Prop} {t c : ℕ} {y : X → κ → Bit} {r : ℚ}
/-- From any input wires that include `W` and the constants, some circuit of cost at most `c` that
calls `bx` outputs `y` with probability at least `r`, on a uniform input. -/
def Val (bx : Ω → (B → Bit) → Prop) (t c : ℕ) (W : Wires X) (y : X → κ → Bit) (r : ℚ) : Prop :=
  ∀ (ι : Type) (w : X → ι → Bit), (∀ g, Has W g → vec w g) → ∃ q : OracleCircuit B κ ι, q.cost t ≤ c ∧ r ≤ avg fun x => q.hit bx (y x) (w x)
theorem Val.le {c' r'} (v : Val bx t c W y r) (h : c ≤ c') (h' : r' ≤ r) : Val bx t c' W y r' := fun ι w s =>
  let ⟨q, a, b⟩ := v ι w s; ⟨q, Nat.le_trans a h, Rat.le_trans h' b⟩
/-- An available vector is a selection of the circuit's wires. -/
theorem pick {v : X → ι → Bit} {w : X → μ → Bit} (h : HasV W v) (s : ∀ g, Has W g → vec w g) : ∃ σ : ι → μ, ∀ x, w x ∘ σ = v x :=
  ⟨fun i => (s _ (h i)).choose, fun x => funext fun i => (congrFun (s _ (h i)).choose_spec x).symm⟩
/-- Output an available vector. -/
theorem Val.out {o : X → κ → Bit} (h : HasV W o) : Val bx t 0 W y (Pr fun x => o x = y x) := fun ι w s =>
  let ⟨σ, e⟩ := pick h s; ⟨.out σ, Nat.le_refl _, le_of_eq (avg_congr fun x => by rw [OracleCircuit.hit, e])⟩
/-- Compute the wires `T` by gates, and go on. -/
theorem Val.gates (d : Cost n W T) : (∀ V : Wires X, (∀ {g}, Has W g → Has V g) → (∀ g, T g → Has V g) → Val bx t c V y r) →
    Val bx t (n + c) W y r := by
  induction d with
  | done q => exact fun k => (k _ id q).le (by omega) Rat.le_refl
  | gate op g h hg hh _ ih =>
    intro k ι w s
    obtain ⟨a, rfl⟩ := s g hg
    obtain ⟨b, rfl⟩ := s h hh
    obtain ⟨q, h1, h2⟩ := ih (fun V up t => k V (fun q => up (q.up fun _ q => .inl (.inl q))) t) (Option ι)
      (fun x o => o.elim (op (w x a) (w x b)) (w x)) fun g q => by
        rcases q with (q | rfl) | q
        · obtain ⟨i, e⟩ := s g (.inl q); exact ⟨some i, e⟩
        · exact ⟨none, rfl⟩
        · obtain ⟨i, e⟩ := s g (.inr q); exact ⟨some i, e⟩
    exact ⟨.gate op a b q, by rw [OracleCircuit.cost]; omega, h2⟩
/-- Some value is at least the mean. -/
theorem exists_ge [Finite Θ] [Nonempty Θ] (f : Θ → ℚ) : ∃ θ, avg f ≤ f θ :=
  (Finite.exists_max f).imp fun _ => avg_le_const
/-- The reduction's own random coins can be fixed at their best value. -/
theorem Val.coin [Finite Θ] [Nonempty Θ] {r : Θ → ℚ} (v : ∀ θ, Val bx t c W y (r θ)) : Val bx t c W y (avg r) :=
  let ⟨θ, h⟩ := exists_ge r; (v θ).le (Nat.le_refl _) h
/-- The wires `W`, read on a larger input through `π`, together with the new wires `U`. -/
def lift (π : Y → X) (W : Wires X) (U : Wires Y) : Wires Y := fun g => (∃ h, W h ∧ g = fun y => h (π y)) ∨ U g
theorem Has.lift (π : Y → X) (U : Wires Y) (q : Has W g) : Has (lift π W U) fun y => g (π y) :=
  q.elim (fun q => .inl (.inl ⟨g, q, rfl⟩)) fun ⟨c, e⟩ => .inr ⟨c, by rw [e]⟩
variable [Finite Ω]
/-- Call the oracle on an available vector, and go on. Its coins join the input, and its answer is a
new wire. -/
theorem Val.call [Finite X] {q : X → B → Bit} (h : HasV W q)
    (v : Val bx t c (lift Prod.fst W (· = fun z : X × Ω => bit (bx z.2 (q z.1)))) (fun z => y z.1) r) : Val bx t (t + c) W y r := fun ι w s => by
  obtain ⟨σ, e⟩ := pick h s
  obtain ⟨p, h1, h2⟩ := v (Option ι) (fun z o => o.elim (bit (bx z.2 (q z.1))) (w z.1)) fun g q => by
    rcases q with (⟨h, a, rfl⟩ | rfl) | ⟨c, rfl⟩
    · obtain ⟨i, rfl⟩ := s h (.inl a); exact ⟨some i, rfl⟩
    · exact ⟨none, rfl⟩
    · obtain ⟨i, e⟩ := s _ (Has.const c); exact ⟨some i, funext fun z => congrFun e z.1⟩
  refine ⟨.call σ p, by rw [OracleCircuit.cost]; omega, ?_⟩
  rw [avg_prod] at h2
  simpa only [OracleCircuit.hit, e, bit] using h2
/-- Two additional gates produce the constants 0 and 1. -/
theorem Val.top {w : X → ι → Bit} (i : ι) (v : Val bx t c (vec w) y r) :
    ∃ q : OracleCircuit B κ ι, q.cost t ≤ c + 2 ∧ r ≤ avg fun x => q.hit bx (y x) (w x) := by
  obtain ⟨q, h1, h2⟩ := v (Option (Option ι)) (fun x o => o.elim 1 fun o => o.elim 0 (w x)) fun g q => by
    rcases q with ⟨i, e⟩ | ⟨c, rfl⟩
    · exact ⟨some (some i), e⟩
    · obtain rfl | rfl := (by decide : ∀ c : Bit, c = 0 ∨ c = 1) c
      · exact ⟨some none, rfl⟩
      · exact ⟨none, rfl⟩
  exact ⟨.gate (fun _ _ => 0) i i (.gate (fun _ _ => 1) none none q), by simp only [OracleCircuit.cost]; omega, h2⟩
end ShannonKEM
