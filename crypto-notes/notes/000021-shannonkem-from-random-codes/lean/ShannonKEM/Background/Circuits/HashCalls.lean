import ShannonKEM.Background.Circuits.Remainders
import ShannonKEM.GeneralForm.Transform
/-! This file defines `Comp H h c W y`, which says that a circuit with queries to the hash function
`H` computes `y` from the wires `W` at cost at most `c`, where each query costs `h`. It proves rules
that build such circuits from gate counts and hash queries, including `Comp.chain` for the hash
chain. It also shows, in `digests`, that any choice of the long hashes of the public key and the
ciphertext can be computed by circuits. -/
noncomputable section
namespace ShannonKEM.Gates
open Classical Sum Transform Counting
variable {X O I D R κ : Type} {W T : Wires X} {h c n N a b l t J lm : ℕ} {y : X → O → Bit}
/-- From any input wires that include `W` and the constants, some circuit of cost at most `c`
computes `y`. It may query the hash function `H`, at the cost `h` each time. -/
def Comp (H : X → (D → Bit) → R → Bit) (h c : ℕ) (W : Wires X) (y : X → O → Bit) : Prop :=
  ∀ (ι : Type) (w : X → ι → Bit), (∀ g, Has W g → vec w g) → ∃ M : Program D R O ι, IsCircuit M ∧ M.cost h ≤ c ∧ ∀ x m, M.run (H x) (w x) m = y x
section
variable {H : X → (D → Bit) → R → Bit}
theorem Comp.le {c'} (k : Comp H h c W y) (q : c ≤ c') : Comp H h c' W y := fun ι w s => let ⟨M, p, a, b⟩ := k ι w s; ⟨M, p, Nat.le_trans a q, b⟩
/-- Output an available vector. -/
theorem Comp.out (k : HasV W y) : Comp H h 0 W y := fun _ _ s => let ⟨σ, e⟩ := ShannonKEM.pick k s; ⟨.out σ, trivial, Nat.le_refl _, fun x _ => e x⟩
/-- Compute the wires `T` by gates, and go on. -/
theorem Comp.gates (d : Cost n W T) : (∀ V : Wires X, (∀ {g}, Has W g → Has V g) → (∀ g, T g → Has V g) → Comp H h c V y) → Comp H h (c + n) W y := by
  induction d with
  | done q => exact fun k => (k _ id q).le (by omega)
  | gate op g g' hg hh _ ih =>
    intro k ι w s
    obtain ⟨a, rfl⟩ := s g hg
    obtain ⟨b, rfl⟩ := s g' hh
    obtain ⟨M, p, h1, h2⟩ := ih (fun V up t => k V (fun q => up (q.up fun _ q => .inl (.inl q))) t) (Option ι) (fun x o => o.elim (op (w x a) (w x b)) (w x)) fun g q => by
      rcases q with (q | rfl) | q
      · obtain ⟨i, e⟩ := s g (.inl q); exact ⟨some i, e⟩
      · exact ⟨none, rfl⟩
      · obtain ⟨i, e⟩ := s g (.inr q); exact ⟨some i, e⟩
    exact ⟨.gate op a b M, p, by rw [Program.cost]; omega, h2⟩
/-- Hash an available vector, and go on. -/
theorem Comp.call {q : X → D → Bit} (hq : HasV W q) (k : ∀ V : Wires X, (∀ {g}, Has W g → Has V g) → HasV V (fun x => H x (q x)) → Comp H h c V y) : Comp H h (c + h) W y := fun ι w s => by
  obtain ⟨σ, e⟩ := ShannonKEM.pick hq s
  obtain ⟨M, p, a, b⟩ := k (both W (vec fun x => H x (q x))) Has.old (fun i => .new ⟨i, rfl⟩) (R ⊕ ι) (fun x => Sum.elim (H x (q x)) (w x)) fun g q => by
    rcases q with (q | ⟨i, e⟩) | q
    · obtain ⟨i, e⟩ := s g (.inl q); exact ⟨inr i, e⟩
    · exact ⟨inl i, e⟩
    · obtain ⟨i, e⟩ := s g (.inr q); exact ⟨inr i, e⟩
  exact ⟨.hash σ M, p, by rw [Program.cost]; omega, fun x m => by rw [Program.run, e]; exact b x m⟩
/-- Performing the same step, of cost `n`, for every index in `I` adds `Nat.card I * n` to the cost. -/
theorem Comp.each [Fintype I] (T : I → Wires X) (step : ∀ i (V : Wires X) c, (∀ {g}, Has W g → Has V g) → (∀ V' : Wires X, (∀ {g}, Has V g → Has V' g) → (∀ g, T i g → Has V' g) → Comp H h c V' y) → Comp H h (c + n) V y)
    (k : ∀ V : Wires X, (∀ {g}, Has W g → Has V g) → (∀ i g, T i g → Has V g) → Comp H h c V y) : Comp H h (c + Nat.card I * n) W y := by
  have key (l : List I) : ∀ V : Wires X, (∀ {g}, Has W g → Has V g) → (∀ V' : Wires X, (∀ {g}, Has V g → Has V' g) → (∀ i ∈ l, ∀ g, T i g → Has V' g) → Comp H h c V' y) → Comp H h (c + l.length * n) V y := by
    induction l with
    | nil => exact fun V _ k => (k V id nofun).le (by omega)
    | cons i l ih =>
      exact fun V up k => (step i V _ up fun V1 u1 s1 => ih V1 (fun q => u1 (up q)) fun V2 u2 s2 => k V2 (fun q => u2 (u1 q)) fun j m =>
        (List.mem_cons.1 m).elim (fun e g q => u2 (s1 g (e ▸ q))) (s2 j)).le (by rw [List.length_cons, Nat.succ_mul]; omega)
  rw [← length_elements]
  exact key (elements I) W id fun V up s => k V up fun i => s i (enum_spec.2 i)
/-- Hash every row of an available table, and go on. -/
theorem Comp.calls [Fintype I] {q : X → I → D → Bit} (hq : HasM W q) (k : ∀ V : Wires X, (∀ {g}, Has W g → Has V g) → HasM V (fun x i => H x (q x i)) → Comp H h c V y) : Comp H h (c + Nat.card I * h) W y :=
  .each (fun i => vec fun x => H x (q x i)) (fun i V _ up k => .call (fun j => up (hq i j)) fun V' u s => k V' u s.vec) fun V up s => k V up fun i => hasV (s i)
/-- Two extra gates produce the constants 0 and 1, which gives a circuit on the inputs `w` alone of
cost at most `c + 2`. -/
theorem Comp.top {ι : Type} {w : X → ι → Bit} (i : ι) (k : Comp H h c (vec w) y) : ∃ M : Program D R O ι, IsCircuit M ∧ M.cost h ≤ c + 2 ∧ ∀ x m, M.run (H x) (w x) m = y x :=
  let ⟨M, p, a, b⟩ := k (Option (Option ι)) (fun x o => o.elim 1 fun o => o.elim 0 (w x)) fun g q => q.elim (fun ⟨i, e⟩ => ⟨some (some i), e⟩) fun ⟨c, e⟩ =>
    (F01 c).elim (fun z => ⟨some none, z ▸ e⟩) fun z => ⟨none, z ▸ e⟩
  ⟨.gate (fun _ _ => 0) i i (.gate (fun _ _ => 1) none none M), p, Nat.add_le_add_right a 2, b⟩
end
/-- The hash input for a block of a stream costs no gates, once its fields are available. -/
theorem has_lab (d j : ℕ) {u : X → Bytes40} {v : X → SaltAndMessage lm → Bit} (hu : HasV W u) (hv : HasV W v) : HasV W fun x => Sum.elim (streamLabel d j (u x)) (v x)
  | .inl (.inl (.inl _)) => .const _ | .inl (.inl (.inr i)) => hu i | .inl (.inr _) => .const _ | .inr i => hv i
theorem has_flat {m : ℕ} {z : X → Table (Fin n) (Fin m)} (hz : HasM W z) (p : ℕ) : Has W fun x => flat (z x) p := by
  unfold flat; split
  · exact hz _ _
  · exact .const _
theorem has_bit {z : X → Fin n → Bit} (hz : HasV W z) (p : ℕ) : Has W fun x => bitAt (z x) p := by
  unfold bitAt; split
  · exact hz _
  · exact .const _
/-- A hash input costs no gates, once its fields are available. -/
theorem has_inp (d j : ℕ) {u : X → Bytes40} {s : X → Fin 256 → Bit} {v : X → SaltAndMessage lm → Bit} (hu : HasV W u) (hs : HasV W s) (hv : HasV W v) : HasV W fun x => hashInput d j (u x) (s x) (v x)
  | .inl (.inl (.inl _)) => .const _ | .inl (.inl (.inr i)) => hu i | .inl (.inr i) => hs i | .inr i => hv i
theorem has_piece (p : ℕ) {z : X → Block} (hz : HasV W z) : HasV W fun x => piece p (z x) := fun i => by
  simp only [piece]; split
  · exact has_bit hz _
  · exact .const _
/-- The hash chain can be computed with one hash query and 256 gates for each link. -/
theorem Comp.chain {H : X → Hash lm} {u : X → Bytes40} {v : X → SaltAndMessage lm → Bit} (hu : HasV W u) (hv : HasV W v) : ∀ (j c : ℕ), (∀ V : Wires X, (∀ {g}, Has W g → Has V g) →
    HasV V (fun x => link (H x) (u x) (v x) j) → HasV V (fun x => chainSum (H x) (u x) (v x) j) → Comp H h c V y) → Comp H h (c + j * (256 + h)) W y
  | 0, c, k => (k W id (fun _ => .const _) fun _ => .const _).le (Nat.le_add_right ..)
  | j + 1, c, k => (Comp.chain hu hv j _ fun V up a b => .call (has_inp 6 j (fun i => up (hu i)) a fun i => up (hv i)) fun V1 u1 z =>
      .gates (Cost.vec (v := fun x => chainSum (H x) (u x) (v x) (j + 1)) fun i => Has.op (· + ·) (u1 (b i)) (has_piece 208 z i)) fun V2 u2 s =>
        k V2 (fun q => u2 (u1 (up q))) (fun i => u2 (has_piece 0 z i)) (hasV s)).le (by rw [Nat.card_fin, Nat.succ_mul j]; omega)
/-- Every function of finitely many bits, at least one, has a circuit: its disjunctive normal
form. -/
theorem anyFn {I O : Type} [Finite I] [Finite O] (i0 : I) (f : (I → Bit) → O → Bit) : ∃ M : Program Empty Empty O I, IsCircuit M ∧ ∀ x m, M.run id x m = f x := by
  have := Fintype.ofFinite I
  have := Fintype.ofFinite O
  refine Exists.imp (fun _ q => ⟨q.1, q.2.2⟩) (Comp.top (h := 1) (H := fun _ => id) (w := id) i0 (.gates (Cost.vec (v := f) fun i => C1.congr (B1.any (fun u x => f u i = 1 ∧ ∀ j, x j = u j) fun u =>
    B1.op And ((Has.const _).c1 (n := 0)) (B1.all _ fun j => C1.un (n := 0) (fun v => bit (v = u j)) (Has.c1 (.inl ⟨j, rfl⟩)))) fun x => ?_) fun V _ s => .out (hasV s)))
  rcases F01 (f x i) with q | q
  · exact (ite_eq_right fun ⟨u, a, b⟩ => by rw [← funext b, q] at a; exact absurd a (by decide)).trans q.symm
  · exact (ite_eq_left ⟨_, q, fun _ => rfl⟩).trans q.symm
/-- Every choice `dig` of the long hashes of the public key and the ciphertext can be computed by
circuits. If these hashes merely select some of their input bits, the only cost is that of Relabel,
which is 512. -/
theorem digests (P : Encryption lm) [Finite P.Pk] [Finite P.Ct] : (∀ dig, ∃ e, P.DigestCost dig e) ∧ ∀ (σ : Fin 512 → Fin 320 ⊕ P.Pk) (τ : Fin 448 → Fin 512 ⊕ Fin 320 ⊕ P.Pk ⊕ P.Ciphertext), P.DigestCost ⟨(· ∘ σ), (· ∘ τ)⟩ 512 :=
  ⟨fun dig => let ⟨M, a, b⟩ := anyFn (inl 0) dig.pkh; let ⟨N, x, y⟩ := anyFn (inl 0) dig.rest; ⟨_, M, N, ⟨a, x⟩, Nat.le_refl _, fun m => ⟨(b · m), (y · m)⟩⟩,
    fun σ τ => ⟨.out σ, .out τ, ⟨trivial, trivial⟩, Nat.le_refl _, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩⟩
end ShannonKEM.Gates
