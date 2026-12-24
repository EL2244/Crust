import QuantumSponge.Circuit.Basic

/-! # Circuits on given qubits

To make a circuit part of a larger one, its input and output have to be on prescribed qubits. Moving them there takes one swap gate
for each. -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Shared.Quantum
open scoped Kronecker
variable {K N ι κ μ In In' Mid Out Out' : Type} {F : N → Type} [∀ a, Fintype (F a)]

namespace InPlace

theorem exists_swap [Fintype ι] [DecidableEq ι] {i j : ι} (h : i ≠ j) :
    ∃ g : PlacedGate (gatesOn 2) ι, g.op = basisMap fun y : ι → Bool => y ∘ Equiv.swap i j := by
  refine ⟨⟨⟨2, basisMap fun x : Fin 2 → Bool => x ∘ Equiv.swap 0 1⟩,
    ⟨le_rfl, isIsometry_basisMap (Equiv.surjective _).injective_comp_right⟩, wire₂ i j h⟩, ?_⟩
  refine (onWires_basisMap _ _).trans (congrArg basisMap (funext fun y => ((eq_overwrite_iff ..).2 ⟨fun a ha => ?_, ?_⟩).symm))
  · exact congrArg y (Equiv.swap_apply_of_ne_of_ne (fun e => ha ⟨0, e.symm⟩) fun e => ha ⟨1, e.symm⟩)
  · exact funext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)

end InPlace

variable [Fintype ι] [DecidableEq ι] [Fintype In] [Fintype Mid] [Fintype Out] [Fintype Out']

/-- A circuit on the qubits `ι` applies `V k` to states that are written on them by `codeIn` and `codeOut`. -/
def InPlace (O : K → ∀ a, Op (F a → Bool)) (codeIn : In → ι → Bool) (codeOut : Out → ι → Bool) (V : K → Matrix Out In ℂ)
    (gates queries : ℕ) : Prop :=
  ∃ C : QOracleCircuit (gatesOn 2) F ι, gateCount C ≤ gates ∧ C.queries ≤ queries ∧
    ∀ k, C.op (O k) * basisMap codeIn = basisMap codeOut * V k

namespace InPlace
variable {O : K → ∀ a, Op (F a → Bool)} {f : In → ι → Bool} {g : Out → ι → Bool} {V : K → Matrix Out In ℂ} {s s' q q' : ℕ}

omit [Fintype In] in
theorem congr {f' g' V'} (h : InPlace O f g V s q) (hs : s ≤ s') (hq : q ≤ q') (ef : ∀ x, f x = f' x) (eg : ∀ x, g x = g' x)
    (e : ∀ k, V k = V' k) : InPlace O f' g' V' s' q' := by
  obtain ⟨rfl, rfl, rfl⟩ : f = f' ∧ g = g' ∧ V = V' := ⟨funext ef, funext eg, funext e⟩
  exact h.imp fun _ h => ⟨h.1.trans hs, h.2.1.trans hq, h.2.2⟩

theorem one [DecidableEq In] : InPlace O f f (fun _ => 1) s q :=
  ⟨[], s.zero_le, q.zero_le, fun _ => (Matrix.one_mul _).trans (Matrix.mul_one _).symm⟩

omit [Fintype In] in
theorem gate (G : PlacedGate (gatesOn 2) ι) {U : Matrix Out In ℂ} (h : G.op * basisMap f = basisMap g * U) :
    InPlace O f g (fun _ => U) 1 0 :=
  ⟨[.gate G], le_rfl, le_rfl, fun _ => by rwa [QOracleCircuit.op, QOracleCircuit.op, Matrix.one_mul]⟩

omit [Fintype In] in
theorem trans {m : Mid → ι → Bool} {U : K → Matrix Mid In ℂ} {V : K → Matrix Out Mid ℂ} (first : InPlace O f m U s q)
    (second : InPlace O m g V s' q') : InPlace O f g (fun k => V k * U k) (s + s') (q + q') := by
  obtain ⟨C, gatesC, queriesC, hC⟩ := first
  obtain ⟨D, gatesD, queriesD, hD⟩ := second
  refine ⟨C ++ D, by rw [gateCount_append]; omega, by rw [QOracleCircuit.queries_append]; omega, fun k => ?_⟩
  rw [QOracleCircuit.op_append, Matrix.mul_assoc, hC, ← Matrix.mul_assoc, hD, Matrix.mul_assoc]

omit [Fintype In] in
/-- The basis states may be renamed. -/
theorem submatrix (h : InPlace O f g V s q) (e : In' → In) (e' : Out' ≃ Out) :
    InPlace O (fun x => f (e x)) (fun x => g (e' x)) (fun k => (V k).submatrix e' e) s q := by
  obtain ⟨C, gates, queries, hC⟩ := h
  refine ⟨C, gates, queries, fun k => Matrix.ext fun y x => ?_⟩
  exact (congrFun₂ (hC k) y (e x)).trans (e'.sum_comp fun o => basisMap g y o * V k o (e x)).symm

omit [Fintype In] in
/-- The same circuit on the qubits `w` of a larger system, whose other qubits hold a register `W`. -/
theorem beside {W : Type} [Fintype W] [DecidableEq W] [Fintype κ] [DecidableEq κ] (h : InPlace O f g V s q) (w : ι ↪ κ)
    (rest : W → κ → Bool) :
    InPlace O (fun x : In × W => overwrite w (f x.1) (rest x.2)) (fun x : Out × W => overwrite w (g x.1) (rest x.2))
      (fun k => V k ⊗ₖ (1 : Op W)) s q := by
  obtain ⟨C, gates, queries, hC⟩ := h
  refine ⟨C.relabel w, (gateCount_relabel C w).trans_le gates, (C.queries_relabel w).trans_le queries, fun k => ?_⟩
  ext y ⟨x, a⟩
  have inside : onWires w (C.op (O k)) * basisMap (overwrite w · (rest a)) = basisMap (overwrite w · (rest a)) * C.op (O k) := by
    ext y v
    have same : (∀ i, i ∉ Set.range w → y i = overwrite w v (rest a) i) ↔ ∀ i, i ∉ Set.range w → y i = rest a i :=
      forall₂_congr fun i hi => by rw [overwrite_of_notMem _ _ _ hi]
    rw [mul_basisMap, submatrix_apply, id, Matrix.mul_apply]
    by_cases agree : ∀ i, i ∉ Set.range w → y i = rest a i
    · rw [onWires_of_agree _ _ (same.2 agree)]
      simp only [basisMap_apply, eq_overwrite_iff, eq_true agree]
      simp
    · rw [onWires_of_not_agree _ _ (mt same.1 agree)]
      simp only [basisMap_apply, eq_overwrite_iff, eq_false agree]
      simp
  have column := congrArg (fun A => (A * basisMap f) y x) inside
  simp only [Matrix.mul_assoc, hC] at column
  rw [basisMap_mul_basisMap, mul_basisMap, ← Matrix.mul_assoc, basisMap_mul_basisMap] at column
  rw [QOracleCircuit.op_relabel, mul_basisMap]
  refine column.trans ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun o _ => ?_
  rw [Fintype.sum_eq_single a fun a' ne => by simp [ne]]
  simp [basisMap_apply]

/-- Moves a register from the qubits `a` to the qubits `b`. -/
theorem move [Fintype κ] [DecidableEq In] (code : In → κ → Bool) (a b : κ ↪ ι) :
    InPlace O (onQubits a ∘ code) (onQubits b ∘ code) (fun _ => 1) (Fintype.card κ) 0 := by
  classical
  suffices ∀ (wrong : Finset κ) (a : κ ↪ ι), (∀ i ∉ wrong, a i = b i) →
      InPlace O (onQubits a ∘ code) (onQubits b ∘ code) (fun _ => 1) #wrong 0 from this univ a fun i h => (h (mem_univ i)).elim
  intro wrong
  induction wrong using Finset.induction with
  | empty => intro a same; obtain rfl : a = b := Function.Embedding.ext fun i => same i (by simp); exact .one
  | insert i wrong new ih =>
    intro a same
    rw [card_insert_of_notMem new]
    by_cases right : a i = b i
    · exact (ih a fun j hj => if e : j = i then e ▸ right else same j (by simp [e, hj])).congr (Nat.le_succ _) le_rfl
        (fun _ => rfl) (fun _ => rfl) fun _ => rfl
    obtain ⟨G, hG⟩ := exists_swap right
    let a' := a.trans (Equiv.swap (a i) (b i)).toEmbedding
    have swapped (x : κ → Bool) : overwrite a x (fun _ => false) ∘ Equiv.swap (a i) (b i) = overwrite a' x fun _ => false :=
      (eq_overwrite_iff ..).2 ⟨fun p hp => overwrite_of_notMem a x _ fun ⟨j, e⟩ => hp ⟨j, by simp [a', e]⟩,
        funext fun j => by simp [a']⟩
    have step : InPlace O (onQubits a ∘ code) (onQubits a' ∘ code) (fun _ => 1) 1 0 := .gate G (by
      rw [hG, basisMap_mul_basisMap, Matrix.mul_one]
      exact congrArg basisMap (funext fun x => swapped (code x)))
    refine (step.trans (ih a' fun j hj => ?_)).congr (Nat.add_comm _ _).le le_rfl (fun _ => rfl) (fun _ => rfl) fun _ => mul_one 1
    by_cases e : j = i
    · rw [e]; exact Equiv.swap_apply_left _ _
    · have placed := same j (by simp [e, hj])
      exact (Equiv.swap_apply_of_ne_of_ne (a.injective.ne e) (placed ▸ b.injective.ne e)).trans placed

end InPlace

/-- A circuit can be put into any system with enough qubits, with its input and output anywhere. -/
theorem HasCircuit.inPlace [Fintype κ] [Fintype μ] [DecidableEq In] [DecidableEq Out] {O : K → ∀ a, Op (F a → Bool)}
    {codeIn : In → κ → Bool} {codeOut : Out → μ → Bool} {V : K → Matrix Out In ℂ} {s q : ℕ} (h : HasCircuit O codeIn codeOut V s q) :
    ∃ n, ∀ (ι : Type) [Fintype ι] [DecidableEq ι], n ≤ Fintype.card ι → ∀ (a : κ ↪ ι) (b : μ ↪ ι),
      InPlace O (onQubits a ∘ codeIn) (onQubits b ∘ codeOut) V (Fintype.card κ + s + Fintype.card μ) q := by
  obtain ⟨n, C, input, output, h⟩ := h
  refine ⟨n, fun ι _ _ large a b => ?_⟩
  obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin n).trans_le large)
  have twice {κ : Type} (u : κ ↪ Fin n) (x : κ → Bool) :
      overwrite w (overwrite u x fun _ => false) (fun _ => false) = overwrite (u.trans w) x fun _ => false :=
    (u.injective.extend_comp w.injective x fun _ => false).symm
  have own : InPlace O (onQubits input ∘ codeIn) (onQubits output ∘ codeOut) V s q := ⟨C, h⟩
  have inside : InPlace O (onQubits (input.trans w) ∘ codeIn) (onQubits (output.trans w) ∘ codeOut) V s q :=
    ((own.beside w fun (_ : Unit) _ => false).submatrix (·, ()) (Equiv.prodPUnit Out).symm).congr le_rfl le_rfl
      (fun _ => twice _ _) (fun _ => twice _ _) fun _ => Matrix.ext fun _ _ => mul_one _
  exact (((InPlace.move codeIn a _).trans inside).trans (.move codeOut _ b)).congr le_rfl (by omega) (fun _ => rfl) (fun _ => rfl)
    fun _ => by rw [Matrix.one_mul, Matrix.mul_one]

end QuantumSponge
