import Shared.Complexity.PolyTime.Circuit.Sized

/-!
# Uniform circuits, with sizes up to a constant factor

`UCircO e f s` says that circuits of `O(s + 1)` gates for `f` are written in polynomial time. The rules keep the bound `s`
fixed, except for those that repeat a circuit a growing number of times.
-/

noncomputable section
namespace Complexity

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {W X Y Z ι : α → Type} [∀ a, Bits (W a)] [∀ a, Coded (Idx (W a))]
  [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))] [∀ a, Bits (Z a)]
  [∀ a, Coded (Idx (Z a))] [∀ a, Coded (ι a)] {s t : α → ℕ} {f : ∀ a, X a → Y a}

/-- Circuits of `O(s a + 1)` gates for `f a` are written in polynomial time. -/
def UCircO (e : α → Tree) (f : ∀ a, X a → Y a) (s : α → ℕ) : Prop := ∃ C, UCirc e f fun a => C * (s a + 1)

theorem UCirc.bigO (h : UCirc e f s) : UCircO e f s := ⟨1, h.mono fun _ => by omega⟩

theorem UProj.bigO (h : UProj e f) : UCircO e f s := h.uCirc.bigO

/-- Any circuits are written in polynomial time, if their description is added to the code of the parameters. -/
theorem exists_uCirc_of_hasCirc (hX : Listed e fun a => Idx (X a)) (hY : Listed e fun a => Idx (Y a)) (hs : PBound e s)
    (h : ∀ a, HasCirc (f a) (s a)) : ∃ advice : α → Tree, PTree advice e ∧ UCirc advice f s := by
  choose C run using fun a => hasCirc_iff_gates.1 (h a)
  obtain ⟨gates, -, written⟩ := exists_uGates C hX hY hs
  exact ⟨fun a => .node (e a) (gates a), PTree.self.fst, s, C, written.pull (fun a => a) PTree.self.snd,
    fun a => ⟨le_rfl, run a⟩⟩

namespace UCircO

theorem hasCirc (h : UCircO e f s) : ∃ C, ∀ a, HasCirc (f a) (C * (s a + 1)) := h.imp fun _ h => h.hasCirc

theorem of_le_mul (h : UCircO e f s) (K : ℕ) (le : ∀ a, s a ≤ K * t a) : UCircO e f t := by
  obtain ⟨C, h⟩ := h
  refine ⟨C * (K + 1), h.mono fun a => ?_⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left C (by have := le a; grind)

theorem mono (h : UCircO e f s) (le : ∀ a, s a ≤ t a) : UCircO e f t := h.of_le_mul 1 fun a => by simpa using le a

theorem congr {g : ∀ a, X a → Y a} (h : UCircO e f s) (eq : ∀ a x, g a x = f a x) : UCircO e g s :=
  h.imp fun _ h => h.congr eq

theorem pull (h : UCircO e f s) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    UCircO e' (fun a => f (φ a)) fun a => s (φ a) := h.imp fun _ h => h.pull φ hφ

theorem comp {g : ∀ a, Y a → Z a} (hg : UCircO e g s) (hf : UCircO e f s) : UCircO e (fun a x => g a (f a x)) s :=
  let ⟨C, hg⟩ := hg
  let ⟨D, hf⟩ := hf
  ⟨C + D, (hg.comp hf).mono fun _ => (add_mul ..).ge⟩

theorem prodMk {g : ∀ a, X a → Z a} (hf : UCircO e f s) (hg : UCircO e g s) : UCircO e (fun a x => (f a x, g a x)) s :=
  let ⟨C, hf⟩ := hf
  let ⟨D, hg⟩ := hg
  ⟨C + D, (hf.prodMk hg).mono fun _ => (add_mul ..).ge⟩

/-- The value of `f` is computed once, and then used together with the input. -/
theorem share {g : ∀ a, X a × Y a → Z a} (hf : UCircO e f s) (hg : UCircO e g s) :
    UCircO e (fun a x => g a (x, f a x)) s := hg.comp (UProj.id.bigO.prodMk hf)

/-- Rewiring the inputs is free. -/
theorem inputs {g : ∀ a, Y a → Z a} (hg : UCircO e g s) (f : ∀ a, X a → Y a) (hf : UProj e f) :
    UCircO e (fun a x => g a (f a x)) s := hg.comp hf.bigO

/-- Rewiring the outputs is free. -/
theorem outputs (hf : UCircO e f s) (g : ∀ a, Y a → Z a) (hg : UProj e g) : UCircO e (fun a x => g a (f a x)) s :=
  hg.bigO.comp hf

/-- One circuit for each element of a listed type. -/
theorem pi [∀ a, Fintype (ι a)] {f : ∀ a, X a → ι a → Y a} (hι : Listed e ι) (s : α → ℕ)
    (h : UCircO (ext e ι) (fun p x => f p.1 x p.2) fun p => s p.1) :
    UCircO e f fun a => Fintype.card (ι a) * (s a + 1) :=
  let ⟨C, h⟩ := h
  ⟨C, (UCirc.pi_const (s := fun a => C * (s a + 1)) hι h).mono fun a => by grind⟩

/-- A fixed function of finitely many bits. -/
theorem fixed {A B : Type} [Bits A] [Coded (Idx A)] [Faithful A] [Finite A] [Bits B] [Coded (Idx B)] (g : A → B) :
    UCircO e (fun _ => g) s := by
  have := Fintype.ofFinite A
  obtain ⟨C, run⟩ := hasCirc_iff_gates.1 (HasCirc.table g)
  exact ⟨_, fun _ => _, fun _ => C, ⟨.const _, (PTime.const C.op).unlam, (PTime.const C.left).unlam,
    (PTime.const C.right).unlam, (PTime.const C.out).unlam⟩, fun _ => ⟨Nat.le_mul_of_pos_right _ (Nat.succ_pos _), run⟩⟩

/-- A multiplexer with a fixed number of inputs. Its rule is number `o` of finitely many. -/
theorem select {A O N : Type} [Bits A] [Coded (Idx A)] [Faithful A] [Finite A] [Coded O] [Finite O] [Coded N] [Finite N]
    (g : A → O → N) {o : α → O} (ho : PTime e o) (hY : Listed e fun a => Idx (Y a)) :
    UCircO e (fun a (x : A × (N → Y a)) => x.2 (g x.1 (o a))) fun a => len (Y a) := by
  obtain ⟨C, oneBit⟩ :
      UCircO (ext e fun a => Idx (Y a)) (fun p (x : A × (N → Y p.1)) => bit p.2 (x.2 (g x.1 (o p.1)))) fun _ => 0 :=
    ((fixed fun (x : A × (N → F2)) o => x.2 (g x.1 o)).inputs
      (fun (p : Σ a, Idx (Y a)) (x : A × (N → Y p.1)) => (x.1, fun i => bit p.2 (x.2 i))) (by ptime)).outputs
      (fun p y => y (o p.1)) (by ptime)
  exact ⟨C, (UCirc.of_bits (s := fun _ => C * (0 + 1)) hY oneBit).mono fun a => by grind⟩

theorem ite {c : ∀ a, X a → Prop} [∀ a, DecidablePred (c a)] {g : ∀ a, X a → Y a} (hY : Listed e fun a => Idx (Y a))
    (le : ∀ a, len (Y a) ≤ s a) (hc : UCircO e (fun a x => decide (c a x)) s) (hf : UCircO e f s) (hg : UCircO e g s) :
    UCircO e (fun a x => if c a x then f a x else g a x) s :=
  ((((select (fun (b : Bool) _ => b) (.const ()) hY).mono le).inputs
    (fun a (x : Bool × Y a × Y a) => (x.1, fun b => if b = true then x.2.1 else x.2.2)) (by ptime)).comp
      (hc.prodMk (hf.prodMk hg))).congr fun a x => by simp

/-- A state that is updated in `n` successive steps. -/
theorem iterate {n : α → ℕ} (hn : PTime e n) (hY : Listed e fun a => Idx (Y a)) (state : ∀ a, ℕ → X a → Y a)
    {step : ∀ p : Σ a, Fin (n a), X p.1 × Y p.1 → Y p.1} (s : α → ℕ) (start : UProj e fun a => state a 0)
    (hstep : UCircO (ext e fun a => Fin (n a)) step fun p => s p.1)
    (eq : ∀ a (i : Fin (n a)) x, state a (i + 1) x = step ⟨a, i⟩ (x, state a i x)) :
    UCircO e (fun a => state a (n a)) fun a => n a * (s a + 1) :=
  let ⟨C, hstep⟩ := hstep
  ⟨C, (UCirc.iterate (st := state) (step := fun a i => step ⟨a, i⟩) (s := fun a => C * (s a + 1)) hn hY
    (start.uCirc (s := fun _ => 0)) hstep eq).mono fun a => by grind⟩

end UCircO
end Complexity
