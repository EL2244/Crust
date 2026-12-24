import Shared.Complexity.Classes.Recognized
import Shared.Cryptography.Definitions.Obfuscation
import Shared.Cryptography.PublicKey.Programs
import Deniable.Hybrids.Algorithms

/-!
# The assumptions as the paper states them (Section 5.2)

In the shared library, an obfuscator and a one-way function write strings of one length for each `n`. The obfuscator of
Definition 5.2 outputs circuits, of any size, and the outputs of a one-way function may have any lengths. This file does the
padding that leads from these forms to the hypotheses of the main theorem, and back.

A circuit reads strings of one length. So an attacker here is a circuit together with an efficient algorithm `write` that
presents the challenge to it as such a string.
-/

set_option synthInstance.maxSize 2000

noncomputable section
namespace Deniable
open Complexity Cryptography Filter Shared

/-- **Definition 5.2.** One algorithm takes the security parameter and any circuit, and outputs a circuit for the same function. -/
structure CircuitObfuscator where
  obfuscate : ℕ → ∀ {l m : ℕ}, Netlist (Fin l) (Fin m) → Law (Netlist (Fin l) (Fin m))
  time : PPT fun (a : ℕ × ℕ × ℕ) (C : Netlist (Fin a.2.1) (Fin a.2.2)) => obfuscate a.1 C
  correct : ∀ n {l m} (C : Netlist (Fin l) (Fin m)), ∀ N ∈ (obfuscate n C).support, N.run = C.run
  hides : ∀ {l m s : ℕ → ℕ}, PolyTime l → PolyTime m → PolyTime s →
    ∀ C C' : ∀ n, Gates (Fin (l n)) (Fin (m n)) (s n), (∀ n, (C n).run = (C' n).run) →
    ∀ {p : ℕ → ℕ} (write : ∀ n, Netlist (Fin (l n)) (Fin (m n)) → Str (p n)), Efficient write →
      Indistinguishable (fun n => (obfuscate n ⟨s n, C n⟩).map (write n)) fun n => (obfuscate n ⟨s n, C' n⟩).map (write n)

/-- A one-way function whose outputs may have any lengths. -/
structure OneWayFunction where
  f : ∀ n, Str n → List F2
  time : Efficient f
  hard : ∀ {p : ℕ → ℕ} (write : ∀ n, List F2 → Str (p n)), Efficient write → Polynomially fun n S ε =>
    ∀ A : Str (p n) → Str n, HasCirc A S → ((unif (Str n)).pr fun x => f n (A (write n (f n x))) = f n x) ≤ ε

/-- The circuits that the shared library's obfuscator takes. -/
abbrev Square (n : ℕ) : Type := Gates (Fin n) (Fin n) n

/-- The circuit that outputs zeros. -/
def blank (n : ℕ) : Square n := ⟨fun _ _ _ => 0, fun _ => .inr (.inl 0), fun _ => .inr (.inl 0), fun _ => .inr (.inl 0)⟩

theorem CircuitObfuscator.perfectObfuscationExists (O : CircuitObfuscator) : PerfectObfuscationExists Polynomially := by
  have hn : PTime (ext enc Square) fun q => q.1 := by ptime
  have hC : PTime (ext enc Square) fun q => q.2 := by ptime
  have time : PSample (ext enc Square) fun q => O.obfuscate q.1 ⟨q.1, q.2⟩ :=
    (ppt_iff.1 O.time).pull (fun q : Σ n, Square n => ⟨(q.1, q.1, q.1), q.1, q.2⟩)
      (PTree.node (PTree.node hn (PTree.node hn hn)) (PTree.node hn hC))
  -- The obfuscations of square circuits are short, so they can all be written as strings of one length.
  obtain ⟨b, hb, short⟩ := small_support time
  obtain ⟨c, hc, le⟩ := hb.exists_forall_le (Bounded.gates (by ptime) (by ptime) (by ptime))
  have hblank : PTime enc blank := PTime.gatesMk (by ptime) (by ptime) (by ptime) (by ptime)
  obtain ⟨p, write, read, read_write⟩ := exists_write_read (P := fun n N => ∃ C : Square n, N ∈ (O.obfuscate n ⟨n, C⟩).support)
    ⟨c, hc, fun n N ⟨C, mem⟩ => (short ⟨n, C⟩ N mem).trans (le ⟨n, C⟩)⟩ (fun n => ⟨n, blank n⟩) (PTree.node PTime.self hblank)
    (Recognized.sigma (by ptime) (Recognized.gates (by ptime) (by ptime) (by ptime)))
  refine ⟨p, fun n => ⟨fun C => (O.obfuscate n ⟨n, C⟩).map fun N => write N, fun s => Netlist.run (read s)⟩,
    ⟨ppt_iff.2 (time.map (by ptime)), efficient_iff.2 ?_⟩, fun n C => ?_, ?_⟩
  · exact PTime.netlistRun (N := fun q : Σ n, Str (p n) × Str n => read q.2.1) (x := fun q => q.2.2) (by ptime) (by ptime)
  · refine (Law.pr_eq_zero_iff.2 fun s written => ?_).le
    obtain ⟨N, mem, rfl⟩ := Law.mem_support_map.1 written
    exact not_not.2 ((congrArg Netlist.run (read_write n N ⟨C, mem⟩)).trans (O.correct n _ N mem))
  · let Pair (n : ℕ) := {q : Square n × Square n // q.1.run = q.2.run}
    have (n : ℕ) : Nonempty (Pair n) := ⟨(blank n, blank n), rfl⟩
    have self : PolyTime fun n : ℕ => n := PTime.self.polyTime
    have all := Indistinguishable.forall_of_seq (L := Polynomially) (A := Pair)
      (f := fun n q => (O.obfuscate n ⟨n, q.1.1⟩).map fun N => write N) (g := fun n q => (O.obfuscate n ⟨n, q.1.2⟩).map fun N => write N)
      fun q => O.hides self self self _ _ (fun n => (q n).2) (fun _ N => write N) (efficient_iff.2 write.time)
    exact fun c => (all c).mono fun n h C C' same => h ⟨(C, C'), same⟩

theorem OneWayFunction.oneWayFunctionExists (F : OneWayFunction) : OneWayFunctionExists Polynomially := by
  have time := efficient_iff.1 F.time
  obtain ⟨b, hb, le⟩ := time.size.exists_forall_le (by ptime)
  obtain ⟨p, write, read, read_write⟩ := exists_write_read (X := fun _ => List F2) (P := fun n y => ∃ x, F.f n x = y)
    ⟨b, hb, fun n _ ⟨x, eq⟩ => eq ▸ le ⟨n, x⟩⟩ fun _ => []
  refine ⟨p, fun n x => write (n := n) (F.f n x), efficient_iff.2 (by ptime), fun c => ?_⟩
  filter_upwards [F.hard (fun n y => write (n := n) y) (efficient_iff.2 write.time) c] with n hard A size
  refine le_trans (Law.pr_mono _ fun x same => ?_) (hard A size)
  simpa only [read_write n _ ⟨_, rfl⟩] using congrArg (fun s => read (n := n) s) same

/-! ## The converses

The two structures ask for no more than the hypotheses of the main theorem give, so the forms are equivalent. -/

theorem CircuitObfuscator.of_perfectObfuscationExists (h : PerfectObfuscationExists Polynomially) :
    Nonempty CircuitObfuscator := by
  obtain ⟨q, O, efficient, correct, hides⟩ := h
  let N (a : ℕ × ℕ × ℕ × ℕ) : ℕ := a.1 + a.2.1 + a.2.2.1 + a.2.2.2
  have hq : PTime enc q := (efficient.obf.call PTime.self
    (PTime.gatesMk (by ptime) (by ptime) (by ptime) (by ptime) : PTime enc blank)).length
  have hN : PTime enc N := by simp only [N]; ptime
  -- The evaluation of a given program is written as a circuit.
  obtain ⟨compile, time, run⟩ := PTime.exists_netlist (e := ext enc fun a => Str (q (N a)))
    (f := fun p (x : Str p.1.2.1) => (Padding.read ((O (N p.1)).eval p.2 (Padding.write (N p.1) x)) : Str p.1.2.2.1))
    (by ptime [efficient.eval.call₂])
  have compiles : Efficient (Y := fun a => Netlist (Fin a.2.1) (Fin a.2.2.1)) fun a (p : Str (q (N a))) => compile ⟨a, p⟩ :=
    PTime.polyTime time
  refine ⟨⟨fun n l m C => ((O (N (n, l, m, C.1))).obf (Padding.circuit _ C.2)).map fun p => compile ⟨(n, l, m, C.1), p⟩,
    ppt_iff.2 ?_, fun n l m C _ mem => ?_, fun {l m s} hl hm hs C C' same p write hwrite => ?_⟩⟩
  · let X (a : ℕ × ℕ × ℕ) := Netlist (Fin a.2.1) (Fin a.2.2)
    have shape : PTime (ext enc X) fun p => (p.1.1, p.1.2.1, p.1.2.2, p.2.1) := by ptime
    have size : PTime (ext enc X) fun p => N (p.1.1, p.1.2.1, p.1.2.2, p.2.1) := hN.pull _ shape
    refine PSample.map (efficient.obf.call size (Padding.ptime_circuit (by ptime) (by ptime) (by ptime) size (by ptime))) ?_
    exact compiles.call shape.weaken .var
  · obtain ⟨p, made, rfl⟩ := Law.mem_support_map.1 mem
    have eq := not_not.1 (Law.pr_eq_zero_iff.1 ((correct _ _).antisymm (Law.pr_nonneg _ _)) p made)
    rw [run]
    funext x
    simp only [eq]
    rw [Padding.run_circuit (by simp only [N]; omega), Padding.read_write (by simp [N]; omega), Padding.read_write (by simp [N]; omega)]
    rfl
  · have := hl.ptime
    have := hm.ptime
    have := hs.ptime
    have secure : Indistinguishable (fun n => (O (N (n, l n, m n, s n))).obf (Padding.circuit _ (C n)))
        fun n => (O (N (n, l n, m n, s n))).obf (Padding.circuit _ (C' n)) :=
      Level.imp (Level.comp (k := fun n => N (n, l n, m n, s n)) (c := 1) hides (by monotonic)
        (.of_forall fun n => by simp only [N, pow_one]; omega)) (by monotonic) <| .of_forall fun n S ε h => h _ _ <| funext fun z => by
          rw [Padding.run_circuit (by simp only [N]; omega), Padding.run_circuit (by simp only [N]; omega), same]
    refine secure.map (f := fun n p => write n (compile ⟨(n, l n, m n, s n), p⟩)) ?_
    have shape : PTime enc fun n => (n, l n, m n, s n) := by ptime
    have length : PTime enc fun n => q (N (n, l n, m n, s n)) := hq.pull _ (hN.pull _ shape)
    have written : Efficient fun n (p : Str (q (N (n, l n, m n, s n)))) => write n (compile ⟨(n, l n, m n, s n), p⟩) :=
      efficient_iff.2 (hwrite.call (by ptime) (compiles.call shape.weaken .var))
    have := written.length (x := fun _ => 0) (by ptime)
    exact written.polySize

theorem OneWayFunction.of_oneWayFunctionExists (h : OneWayFunctionExists Polynomially) : Nonempty OneWayFunction := by
  obtain ⟨m, f, time, hard⟩ := h
  have hm := time.length (x := fun _ => 0) (by ptime)
  refine ⟨⟨fun n x => List.ofFn (f n x), by efficient [time.call], fun {p} write hwrite => ?_⟩⟩
  have hp := hwrite.length (x := fun _ => []) (by ptime)
  obtain ⟨t, ht, circ⟩ := Efficient.polySize (f := fun n (y : Str (m n)) => write n (List.ofFn y)) (by efficient [hwrite.call])
  refine hard.of_reduces (.linear (by monotonic) (fun _ _ _ _ _ h hS hε A hA => (h A (hA.mono hS)).trans hε)
    (.const 1) ht (.const 1) (.of_forall fun n S ε _ h A hA => ?_))
  simpa only [List.ofFn_inj, Nat.cast_one, one_mul] using h _ ((hA.comp (circ n)).mono (by omega))

/-- The map that leaves a circuit as it is keeps its function, but is no obfuscator. -/
theorem CircuitObfuscator.not_identity (O : CircuitObfuscator) :
    ¬∀ n {l m} (C : Netlist (Fin l) (Fin m)), O.obfuscate n C = .pure C := fun same => by
  classical
  have one : PolyTime fun _ : ℕ => 1 := (PTime.const 1).polyTime
  have ne : (⟨1, { blank 1 with op := fun _ _ _ => 1 }⟩ : Netlist (Fin 1) (Fin 1)) ≠ ⟨1, blank 1⟩ := fun h =>
    one_ne_zero (congrFun (congrFun (congrFun (congrArg Gates.op (eq_of_heq (Sigma.mk.inj h).2)) 0) 0) 0)
  have hides := O.hides one one one (fun _ => { blank 1 with op := fun _ _ _ => 1 }) (fun _ => blank 1) (fun _ => rfl)
    (p := fun _ => 1) (fun _ N => if N = ⟨1, blank 1⟩ then 0 else 1)
    (efficient_iff.2 (.ite (.eq .var (.const _)) (.const _) (.const _)))
  simpa [same, ne, Law.pr_pure] using
    indistinguishable_iff_negligible.1 hides (fun _ v => v 0) (.of_isProj fun _ => by fun_prop) 0

end Deniable
