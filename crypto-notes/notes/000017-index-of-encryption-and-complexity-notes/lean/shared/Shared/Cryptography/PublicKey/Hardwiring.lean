import Shared.Complexity.PolyTime.Machine.Gates
import Shared.Cryptography.Definitions.ProgramObfuscation
import Shared.Cryptography.PublicKey.Padding

/-! # Wiring a key into a circuit -/

noncomputable section
namespace Cryptography
open Complexity

section
variable {η ι κ : Type} {s : ℕ}

/-- A wire from an input `j : η` becomes the constant `h j`. -/
def fixWire (h : η → F2) (v : (η ⊕ ι) ⊕ F2 ⊕ Fin s) : ι ⊕ F2 ⊕ Fin s :=
  v.elim (fun v => v.elim (fun j => .inr (.inl (h j))) fun i => .inl i) fun v => .inr v

/-- The circuit `C` with its first group of inputs fixed to `h`. -/
def hardwire (C : Gates (η ⊕ ι) κ s) (h : η → F2) : Gates ι κ s :=
  ⟨C.op, fun g => fixWire h (C.left g), fun g => fixWire h (C.right g), fun k => fixWire h (C.out k)⟩

theorem run_hardwire (C : Gates (η ⊕ ι) κ s) (h : η → F2) (x : ι → F2) :
    (hardwire C h).run x = C.run (Sum.elim h x) := by
  have read (w g) (v : (η ⊕ ι) ⊕ F2 ⊕ Fin s) : Gates.read x w g (fixWire h v) = Gates.read (Sum.elim h x) w g v := by
    rcases v with (_ | _) | _ <;> rfl
  have value : (hardwire C h).value x = C.value (Sum.elim h x) :=
    Gates.value_unique _ _ fun g => by simp only [hardwire, read]; exact C.value_eq _ g
  funext k
  rw [Gates.run_apply, Gates.run_apply, value]
  change (fixWire h (C.out k)).elim _ _ = _
  rcases C.out k with (_ | _) | _ <;> rfl

/-- One bit for each place where a circuit can hold a constant. -/
abbrev Constants (κ : Type) (s : ℕ) : Type := Str s × Str s × (κ → F2)

/-- If the wire `v` is a constant, it becomes the constant `b`. -/
def setConstant (b : F2) (v : ι ⊕ F2 ⊕ Fin s) : ι ⊕ F2 ⊕ Fin s :=
  v.elim (fun i => .inl i) fun v => v.elim (fun _ => .inr (.inl b)) fun g => .inr (.inr g)

/-- The circuit of the same shape as `C` whose constants are `c`. -/
def withConstants (C : Gates ι κ s) (c : Constants κ s) : Gates ι κ s :=
  ⟨C.op, fun g => setConstant (c.1 g) (C.left g), fun g => setConstant (c.2.1 g) (C.right g),
    fun k => setConstant (c.2.2 k) (C.out k)⟩

/-- The shape of the circuit does not depend on the key, and each of its constants is a bit of the key or is fixed. -/
theorem exists_constants {H : Type} [Bits H] [Finite κ] (C : Gates (Idx H ⊕ ι) κ s) :
    ∃ c : H → Constants κ s, IsProj c ∧ ∀ h, hardwire C (bits h) = withConstants (hardwire C 0) (c h) := by
  have one (v : (Idx H ⊕ ι) ⊕ F2 ⊕ Fin s) :
      ∃ b : H → F2, IsProj b ∧ ∀ h, fixWire (bits h) v = setConstant (b h) (fixWire 0 v) := by
    rcases v with (j | _) | c | _
    exacts [⟨bit j, IsProj.id.bit j, fun _ => rfl⟩, ⟨_, .const 0, fun _ => rfl⟩, ⟨_, .const c, fun _ => rfl⟩,
      ⟨_, .const 0, fun _ => rfl⟩]
  choose b proj eq using one
  exact ⟨fun h => (fun g => b (C.left g) h, fun g => b (C.right g) h, fun k => b (C.out k) h),
    (IsProj.pi fun _ => proj _).prodMk ((IsProj.pi fun _ => proj _).prodMk (.pi fun _ => proj _)),
    fun h => by simp only [hardwire, withConstants, eq]⟩

theorem implements_hardwire {H X Y : Type} [Bits H] [Bits X] [Bits Y] {G : H → X → Y}
    {C : Gates (Idx H ⊕ Idx X) (Idx Y) s} (run : ∀ p : H × X, C.run (bits p) = bits (G p.1 p.2)) (h : H) :
    Implements ⟨s, hardwire C (bits h)⟩ (G h) := fun x =>
  (run_hardwire C _ _).trans <| (congrArg C.run <| funext fun i => by cases i <;> rfl).trans (run (h, x))

end

universe u
variable {α : Type u} {e : α → Tree}

theorem ptime_withConstants {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] [∀ a, Finite (κ a)] {s : α → ℕ}
    {C : ∀ a, Gates (ι a) (κ a) (s a)} {c : ∀ a, Constants (κ a) (s a)} (hκ : Listed e κ) (hs : PTime e s)
    (hC : PTime e C) (hc : PTime e c) : PTime e fun a => withConstants (C a) (c a) := by
  rw [Padding.ptime_gates_iff] at hC ⊢
  have op : PTime e fun a => (C a).op := hC.fst
  have left : PTime e fun a => (C a).left := hC.snd.fst
  have right : PTime e fun a => (C a).right := hC.snd.snd.fst
  have out : PTime e fun a => (C a).out := hC.snd.snd.snd
  simp only [withConstants, setConstant]
  ptime

/-- A circuit for a polynomial-time map can be written in polynomial time. -/
theorem exists_netlist_of_ptime {X Y : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))]
    [∀ a, Bits (Y a)] [∀ a, Coded (Y a)] [∀ a, Coded (Idx (Y a))] {f : ∀ a, X a → Y a}
    (hf : PTime (ext e X) fun p => f p.1 p.2) (hX : PSpace e X) (hY : PSpace e Y) :
    ∃ C : ∀ a, Netlist (Idx (X a)) (Idx (Y a)), PTime e C ∧ ∀ a, Implements (C a) (f a) := by
  have base : PTree (fun p : Σ a, X a => .node (e p.1) (enc (bits p.2))) fun p => e p.1 := PTree.self.fst
  obtain ⟨s, C, ⟨size, op, left, right, out⟩, run⟩ :=
    PTime.exists_uGates_on (val := fun _ => bits) (f := fun a x => bits (f a x))
      (.bits (hY.read.pull _ base) (hY.idx.pull _ base) (hf.pull (fun p => p) (base.node hX.write))) hX.idx hY.idx
  have hC : PTime e C := Padding.ptime_gates_iff.2 <| (PTime.lam (.fin size) op).pair <|
    (PTime.lam (.fin size) left).pair <| (PTime.lam (.fin size) right).pair (.lam hY.idx out)
  exact ⟨fun a => ⟨s a, C a⟩, PTree.node size hC, run⟩

end Cryptography
