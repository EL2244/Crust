import LossyFunctions.Construction
import LossyFunctions.Hybrids.Observers
import LossyFunctions.Setting.Efficient
import Shared.Cryptography.PublicKey.Hardwiring

/-!
# An attacker on obfuscated programs is an observer of truth tables
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

/-- A function with its input and output padded to `size` bits. -/
def widen {a b : ℕ} (size : ℕ) (h : Str a → Str b) (x : Str size) : Str size := fit size (h (fit a x))

theorem hasCirc_widen {K : Type} [Bits K] {a b size : ℕ} {g : K → Str a → Str b}
    (h : HasCirc (fun p : K × Str a => g p.1 p.2) size) : HasCirc (fun p : K × Str size => widen size (g p.1) p.2) size :=
  (isProj_resize (m := b) (n := size)).comp_circ (h.comp_proj (f := fun p : K × Str size => (p.1, fit a p.2))
    (.prodMk (.fst .id) ((isProj_resize (m := size) (n := a)).comp (.snd .id))))

@[ptime] theorem ptime_hardwire.{w} {β : Type w} {e : β → Tree} {κ l m s : β → ℕ}
    {C : ∀ b, Gates (Fin (κ b) ⊕ Fin (l b)) (Fin (m b)) (s b)} {key : ∀ b, Str (κ b)} (hm : PTime e m) (hs : PTime e s)
    (hC : PTime e C) (hkey : PTime e key) : PTime e fun b => hardwire (C b) (key b) := by
  unfold hardwire fixWire
  ptime

instance {ι κ : Type} {s : ℕ} : Nonempty (Gates ι κ s) :=
  ⟨⟨fun _ _ _ => 0, fun _ => .inr (.inl 0), fun _ => .inr (.inl 0), fun _ => .inr (.inl 0)⟩⟩

namespace PerfectObfuscator
variable (O : PerfectObfuscator)

/-- The obfuscation of some circuit for `h`. It will not matter which. -/
def obfuscate {a b : ℕ} (size : ℕ) (h : Str a → Str b) : Law (Str (O.length size)) :=
  (O.scheme size).obf (Classical.epsilon fun C => C.run = widen size h)

theorem run_of_mem_support {a b size : ℕ} {h : Str a → Str b} {C : Gates (Fin size) (Fin size) size}
    (e : C.run = widen size h) (ha : a ≤ size) (hb : b ≤ size)
    {key} (mem : key ∈ ((O.scheme size).obf C).support) : O.run size a b key = h := by
  have same := not_not.1 (Law.pr_eq_zero_iff.1 (le_antisymm (O.correct size C) (Law.pr_nonneg _ _)) key mem)
  funext x
  simp only [run, same, e, widen, fit_fit (.inl ha), fit_fit (.inl hb), fit_self]

theorem ptime_length : PTime enc O.length :=
  (O.efficient.obf.call (e := enc) (n := fun s => s) (x := fun s =>
    (⟨fun _ _ _ => 0, fun _ => .inr (.inl 0), fun _ => .inr (.inl 0), fun _ => .inr (.inl 0)⟩ : Gates (Fin s) (Fin s) s))
    (by ptime) (by ptime)).length

theorem efficient_run : Efficient fun p : ℕ × ℕ × ℕ => uncurry (O.run p.1 p.2.1 p.2.2) := by
  unfold run
  efficient [O.efficient.eval.call₂]

variable [Regime] {s size : Scale} {a b : Index → ℕ}

theorem small_run (size : Scale) (ha : Poly ⊤ a) (hb : Poly ⊤ b) : Small₂ ⊤ fun i => O.run (size i) (a i) (b i) :=
  Small.of_efficient O.efficient_run (by ptime [called O.ptime_length]) (by ptime) (fun i => (size i, a i, b i)) (by small)

variable [Attackers]

/-- The obfuscator is subexponentially secure against the given attackers. -/
def Hides : Prop := ∀ {s size : Scale}, s ≪ size → ∀ C C' : ∀ i, Gates (Fin (size i)) (Fin (size i)) (size i),
  (∀* i, (C i).run = (C' i).run) → Hidden s (fun i => (O.scheme (size i)).obf (C i)) fun i => (O.scheme (size i)).obf (C' i)

variable {O}

theorem Hides.obfuscate (hO : O.Hides) (fits : s ≪ size) {C : ∀ i, Gates (Fin (size i)) (Fin (size i)) (size i)}
    {h : ∀ i, Str (a i) → Str (b i)} (e : ∀* i, (C i).run = widen (size i) (h i)) :
    Hidden s (fun i => (O.scheme (size i)).obf (C i)) fun i => O.obfuscate (size i) (h i) :=
  hO fits _ _ (e.mono fun i e => e.trans (Classical.epsilon_spec (p := fun C : Gates _ _ _ => C.run = widen _ (h i)) ⟨_, e⟩).symm)

/-- It does not matter how a random program is written as a circuit. -/
theorem Hides.any_circuit (hO : O.Hides) (fits : s ≪ size) {K : Index → Type} (μ : ∀ i, Law (K i))
    (C : ∀ i, K i → Gates (Fin (size i)) (Fin (size i)) (size i)) (g : ∀ i, K i → Str (a i) → Str (b i))
    (e : ∀* i, ∀ k, (C i k).run = widen (size i) (g i k)) {φ : ∀ i, Str (O.length (size i)) → ℝ} (hφ : Estimable s φ) :
    (fun i => ((μ i).bind fun k => (O.scheme (size i)).obf (C i k)).ex (φ i)) ~[s]
      fun i => (μ i).ex fun k => (O.obfuscate (size i) (g i k)).ex (φ i) := by
  simp only [Law.ex_bind]
  exact .ex μ fun k => (hO.obfuscate fits (e.mono fun i e => e (k i))).ex hφ

omit [Attackers] in
/-- A small circuit wires a key into a fixed circuit and runs the obfuscator on the result. -/
theorem exists_small_obf {κ : Index → ℕ} (hκ : Poly ⊤ κ) (C : ∀ i, Gates (Fin (κ i) ⊕ Fin (size i)) (Fin (size i)) (size i)) :
    ∃ (r : Index → ℕ) (f : ∀ i, Str (κ i) → Str (r i) → Str (O.length (size i))), Small₂ ⊤ f ∧
      ∀ i key, (O.scheme (size i)).obf (hardwire (C i) key) = law (f i key) := by
  obtain ⟨e, short, hsize, hκ, hC⟩ : ∃ e : Index → Tree, (Poly ⊤ fun i => (e i).size) ∧ PTime e (fun i => size i) ∧ PTime e κ ∧
      PTime e C := by
    have lengths : Poly ⊤ fun i => (enc (size i, κ i)).size := (Poly.scale le_top).size_nat.size_node hκ.size_nat
    have hsize : PTime (fun i => enc (size i, κ i)) fun i => size i := PTree.self.fst
    have hκ : PTime (fun i => enc (size i, κ i)) κ := PTree.self.snd
    obtain ⟨B, hB, le⟩ : Bounded (fun i => enc (size i, κ i)) fun i => Gates (Fin (κ i) ⊕ Fin (size i)) (Fin (size i)) (size i) := by
      ptime
    exact ⟨fun i => .node (enc (size i, κ i)) (enc (C i)),
      lengths.size_node ((Poly.of_pbound hB (fun i => i) lengths).of_le (.of_forall fun i => le i _)),
      PTree.self.fst.fst, PTree.self.fst.snd, PTree.self.snd⟩
  have hlength : PTime e fun i => O.length (size i) := O.ptime_length.pull _ hsize
  obtain ⟨r, f, hr, hf, same⟩ := PSample.common (e := e) (X := fun i => Str (κ i))
    (f := fun i key => (O.scheme (size i)).obf (hardwire (C i) key)) (by ptime [O.efficient.obf.call]) (by ptime)
  refine ⟨r, f, Small.of_ptime (e := e) (f := fun i (p : Str (κ i) × Str (r i)) => f i p.1 p.2) ?_ (by ptime) (by ptime)
    (fun i => i) short, same⟩
  exact hf.pull (fun p : Σ i, Str (κ i) × Str (r i) => ⟨⟨p.1, p.2.1⟩, p.2.2⟩)
    ((PTree.self.fst.node PTree.self.snd.fst).node PTree.self.snd.snd)

/-- A reduction that holds the key can build the program and obfuscate it. -/
theorem Hides.exists_feasible (hO : O.Hides) (fits : s ≪ size) {K : Index → Type} [∀ i, Bits (K i)] [∀ i, Data (K i)]
    {g : ∀ i, K i → Str (a i) → Str (b i)} (hg : Small₂ s g) : ∃ B : ∀ i, K i → Law (Str (O.length (size i))), Feasible B ∧
      ∀ k : ∀ i, K i, Hidden s (fun i => O.obfuscate (size i) (g i (k i))) fun i => B i (k i) := by
  obtain ⟨p, hp, circuit⟩ := hg.circuit
  have template (i) : ∃ C : Gates (Fin (len (K i)) ⊕ Fin (size i)) (Fin (size i)) (size i),
      HasCirc (fun p : K i × Str (a i) => g i p.1 p.2) (size i) → ∀ k, (hardwire C (toStr k)).run = widen (size i) (g i k) := by
    by_cases h : HasCirc (fun p : K i × Str (a i) => g i p.1 p.2) (size i)
    swap
    · exact ⟨Classical.arbitrary _, fun h' => absurd h' h⟩
    obtain ⟨C, run⟩ := hasCirc_iff_gates.1 (hasCirc_widen h)
    refine ⟨C.rename (Sum.map (Finite.equivFin (Idx (K i))) Sigma.fst) fun j => ⟨j, ()⟩, fun _ k => funext fun x => ?_⟩
    rw [run_hardwire, Gates.run_rename]
    funext j
    refine .trans (congrArg (C.run · _) (funext ?_)) (congrFun (run (k, x)) ⟨j, ()⟩)
    rintro (v | v)
    · exact congrArg (bit · k) ((Finite.equivFin (Idx (K i))).symm_apply_apply v)
    · rfl
  choose C hC using template
  obtain ⟨r, f, hf, same⟩ := O.exists_small_obf (hg.dom.left.poly.mono le_top) C
  have name : Small ⊤ fun i => toStr (α := K i) := .of_isProj (fun _ => isProj_toStr) (by small) (by small)
  refine ⟨_, Small.feasible_law (f := fun i k ρ => f i (toStr k) ρ) (by small), fun k A hA => ?_⟩
  simp only [← same]
  exact (hO.obfuscate fits ((circuit.and (hp.le fits)).mono fun i h => hC i (h.1.mono h.2) (k i)) A hA).symm

theorem Hides.estimable (hO : O.Hides) (fits : s ≪ size) {K : Index → Type} [∀ i, Bits (K i)] [∀ i, Data (K i)]
    {g : ∀ i, K i → Str (a i) → Str (b i)} (hg : Small₂ s g) {φ : ∀ i, K i → Str (O.length (size i)) → ℝ}
    (hφ : Estimable s fun i (p : K i × Str (O.length (size i))) => φ i p.1 p.2) :
    Estimable s fun i k => (O.obfuscate (size i) (g i k)).ex (φ i k) :=
  let ⟨_, hB, same⟩ := hO.exists_feasible fits hg
  (Estimable.ex hB hφ).of_near fun k => (same k).ex (hφ.comp (fun i y => (k i, y)) (by small [hφ.dom]))

theorem Hides.observer (hO : O.Hides) (fits : s ≪ size) {φ : ∀ i, Str (O.length (size i)) → ℝ} (hφ : Estimable s φ) :
    Observer s fun i (h : Str (a i) → Str (b i)) => (O.obfuscate (size i) h).ex (φ i) :=
  fun {K} _ _ _ hg =>
    hO.estimable fits hg (φ := fun i _ => φ i) (hφ.comp (fun i (p : K i × Str (O.length (size i))) => p.2) (by small [hφ.dom]))

end PerfectObfuscator

end LossyFunctions
