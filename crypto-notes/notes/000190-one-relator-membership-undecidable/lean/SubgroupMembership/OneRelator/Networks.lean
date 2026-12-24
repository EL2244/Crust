import Mathlib

/-!
# Networks and gadgets (Definition 5.2)

A line is a junction. The value `k` at its in-port `r` is the point `r + ins * k`, and that point leaves by the out-port that
its remainder modulo `outs` selects, with the quotient as its value. A wire passes a value on unchanged.

Gadgets are networks with designated free ports. They can be reversed, put side by side, and wired together.
-/

namespace SubgroupMembership

open Function Relation Sum

/-- Finitely many lines, and wires between their ports. -/
structure Network where
  Line : Type
  [finite : Finite Line]
  /-- The number of in-ports of a line, which will be the speed of `b`. -/
  ins : Line → ℕ
  /-- The number of out-ports of a line, which will be the speed of `a`. -/
  outs : Line → ℕ
  type : ∀ l, ins l = 1 ∧ 0 < outs l ∨ outs l = 1 ∧ 0 < ins l
  /-- `Wire (l, r) (l', r')`: a wire leads from the out-port `r` of `l` to the in-port `r'` of `l'`. -/
  Wire : Line × ℤ → Line × ℤ → Prop
  /-- No port has more than one wire. -/
  unique : ∀ {x y x' y'}, Wire x y → Wire x' y' → (x = x' ↔ y = y')

attribute [instance] Network.finite

namespace Network

variable (net : Network)

/-- A line and a position on it. -/
abbrev Point : Type := net.Line × ℤ

/-- A port and a value at that port. -/
abbrev Value : Type := (net.Line × ℤ) × ℤ

/-- A point as a value at an in-port. -/
def inValue (x : net.Point) : net.Value := ((x.1, x.2 % net.ins x.1), x.2 / net.ins x.1)

/-- A point as a value at an out-port. -/
def outValue (x : net.Point) : net.Value := ((x.1, x.2 % net.outs x.1), x.2 / net.outs x.1)

/-- The graph of the paper's partial injection `θ`. -/
def Step (x y : net.Point) : Prop :=
  net.Wire (net.outValue x).1 (net.inValue y).1 ∧ (net.outValue x).2 = (net.inValue y).2

/-- Some iterate of `θ` takes one point to the other. -/
abbrev Reaches : net.Point → net.Point → Prop := ReflTransGen net.Step

/-- The network takes a value at an in-port to a value at an out-port. -/
inductive Passes : net.Value → net.Value → Prop
  | line (x) : Passes (net.inValue x) (net.outValue x)
  | wire {u x k y v} : Passes u (x, k) → net.Wire x y → Passes (y, k) v → Passes u v

variable {net} {x y x' y' : net.Point} {u v : net.Value}

theorem ins_pos (l : net.Line) : 0 < net.ins l := by have := net.type l; omega

theorem outs_pos (l : net.Line) : 0 < net.outs l := by have := net.type l; omega

private theorem value_injective {L : Type} (m : L → ℕ) : Injective fun x : L × ℤ => ((x.1, x.2 % m x.1), x.2 / m x.1) :=
  LeftInverse.injective (g := fun v : (L × ℤ) × ℤ => (v.1.1, v.1.2 + m v.1.1 * v.2)) fun x => by
    simp [Int.emod_add_mul_ediv]

/-- `θ` is a partial injection. -/
theorem Step.unique (h : net.Step x y) (h' : net.Step x' y') : x = x' ↔ y = y' := by
  have out : net.outValue x = net.outValue x' ↔ x = x' := (value_injective _).eq_iff
  have into : net.inValue y = net.inValue y' ↔ y = y' := (value_injective _).eq_iff
  rw [← out, ← into, Prod.ext_iff, net.unique h.1 h'.1, h.2, h'.2, ← Prod.ext_iff]

/-- A value passes by following `θ`. -/
theorem Passes.reaches (h : net.Passes u v) : ∃ x y, net.inValue x = u ∧ net.outValue y = v ∧ net.Reaches x y := by
  induction h with
  | line x => exact ⟨x, x, rfl, rfl, .refl⟩
  | wire _ wire _ first second =>
    obtain ⟨⟨x, y, hx, hy, before⟩, x', y', hx', hy', after⟩ := And.intro first second
    exact ⟨x, y', hx, hy', before.trans (after.head (by simpa [Step, hy, hx'] using wire))⟩

/-- A value passes in the same way when lines and wires are added. -/
theorem Passes.map {net' : Network} (h : net.Passes u v) (f : net.Line → net'.Line)
    (types : ∀ l, net'.ins (f l) = net.ins l ∧ net'.outs (f l) = net.outs l)
    (wires : ∀ x y, net.Wire x y → net'.Wire (f x.1, x.2) (f y.1, y.2)) :
    net'.Passes ((f u.1.1, u.1.2), u.2) ((f v.1.1, v.1.2), v.2) := by
  induction h with
  | line x => simpa only [inValue, outValue, types] using Passes.line (f x.1, x.2)
  | wire _ wire _ first second => exact first.wire (wires _ _ wire) second

end Network

/-- A network with free in-ports as its entries `I`, and free out-ports as its exits `O`. -/
structure Gadget (I O : Type) extends Network where
  entry : I → Line × ℤ
  exit : O → Line × ℤ
  entry_injective : Injective entry
  exit_injective : Injective exit
  entry_free : ∀ i x, ¬Wire x (entry i)
  exit_free : ∀ o y, ¬Wire (exit o) y

namespace Gadget

variable {I O I' O' U : Type} {k k' k'' : ℕ}

/-- The gadget takes the value `k` at the entry `i` to the value `k'` at the exit `o`. -/
def Takes (g : Gadget I O) (i : I) (k : ℕ) (o : O) (k' : ℕ) : Prop := g.Passes (g.entry i, k) (g.exit o, k')

/-- In-ports and out-ports change places, and all wires turn round. -/
def reverse (g : Gadget I O) : Gadget O I where
  Line := g.Line
  ins := g.outs
  outs := g.ins
  type l := (g.type l).symm
  Wire x y := g.Wire y x
  unique h h' := (g.unique h h').symm
  entry := g.exit
  exit := g.entry
  entry_injective := g.exit_injective
  exit_injective := g.entry_injective
  entry_free := g.exit_free
  exit_free := g.entry_free

theorem Takes.reverse {g : Gadget I O} {i o} (h : g.Takes i k o k') : g.reverse.Takes o k' i k := by
  suffices ∀ {u v}, g.Passes u v → g.reverse.Passes v u from this h
  intro u v h
  induction h with
  | line x => exact .line (net := g.reverse.toNetwork) x
  | wire _ wire _ first second => exact second.wire wire first

/-- Renames the entries and exits, and may forget some. -/
def select (g : Gadget I O) (entries : I' ↪ I) (exits : O' ↪ O) : Gadget I' O' where
  toNetwork := g.toNetwork
  entry i := g.entry (entries i)
  exit o := g.exit (exits o)
  entry_injective := g.entry_injective.comp entries.injective
  exit_injective := g.exit_injective.comp exits.injective
  entry_free _ := g.entry_free _
  exit_free _ := g.exit_free _

/-- Two gadgets side by side. -/
def beside (g : Gadget I O) (h : Gadget I' O') : Gadget (I ⊕ I') (O ⊕ O') where
  Line := g.Line ⊕ h.Line
  ins := Sum.elim g.ins h.ins
  outs := Sum.elim g.outs h.outs
  type | inl l => g.type l | inr l => h.type l
  Wire
    | (inl l, r), (inl l', r') => g.Wire (l, r) (l', r')
    | (inr l, r), (inr l', r') => h.Wire (l, r) (l', r')
    | _, _ => False
  unique := by
    rintro ⟨_ | _, _⟩ ⟨_ | _, _⟩ ⟨_ | _, _⟩ ⟨_ | _, _⟩ w w' <;> try contradiction
    exacts [by simpa using g.unique w w', by simp, by simp, by simpa using h.unique w w']
  entry | inl i => (inl (g.entry i).1, (g.entry i).2) | inr i => (inr (h.entry i).1, (h.entry i).2)
  exit | inl o => (inl (g.exit o).1, (g.exit o).2) | inr o => (inr (h.exit o).1, (h.exit o).2)
  entry_injective := by
    rintro (_ | _) (_ | _) <;> simp <;> simp [← and_imp, ← Prod.ext_iff, g.entry_injective.eq_iff, h.entry_injective.eq_iff]
  exit_injective := by
    rintro (_ | _) (_ | _) <;> simp <;> simp [← and_imp, ← Prod.ext_iff, g.exit_injective.eq_iff, h.exit_injective.eq_iff]
  entry_free := by
    rintro (i | i) ⟨_ | _, _⟩
    exacts [g.entry_free i _, id, id, h.entry_free i _]
  exit_free := by
    rintro (o | o) ⟨_ | _, _⟩
    exacts [g.exit_free o _, id, id, h.exit_free o _]

theorem Takes.left {g : Gadget I O} {h : Gadget I' O'} {i o} (takes : g.Takes i k o k') :
    (g.beside h).Takes (inl i) k (inl o) k' :=
  Network.Passes.map (net' := (g.beside h).toNetwork) takes inl (fun _ => ⟨rfl, rfl⟩) fun _ _ => id

theorem Takes.right {g : Gadget I O} {h : Gadget I' O'} {i o} (takes : h.Takes i k o k') :
    (g.beside h).Takes (inr i) k (inr o) k' :=
  Network.Passes.map (net' := (g.beside h).toNetwork) takes inr (fun _ => ⟨rfl, rfl⟩) fun _ _ => id

/-- Wires each exit in `U` back to the entry of the same name. -/
def loop (g : Gadget (I ⊕ U) (O ⊕ U)) : Gadget I O where
  Line := g.Line
  ins := g.ins
  outs := g.outs
  type := g.type
  Wire x y := g.Wire x y ∨ ∃ u, x = g.exit (inr u) ∧ y = g.entry (inr u)
  unique := by
    rintro x y x' y' (w | ⟨u, rfl, rfl⟩) (w' | ⟨u', rfl, rfl⟩)
    · exact g.unique w w'
    · exact iff_of_false (fun e => g.exit_free _ _ (e ▸ w)) fun e => g.entry_free _ _ (e ▸ w)
    · exact iff_of_false (fun e => g.exit_free _ _ (e ▸ w')) fun e => g.entry_free _ _ (e ▸ w')
    · simp [g.exit_injective.eq_iff, g.entry_injective.eq_iff]
  entry i := g.entry (inl i)
  exit o := g.exit (inl o)
  entry_injective := g.entry_injective.comp inl_injective
  exit_injective := g.exit_injective.comp inl_injective
  entry_free i x := by simp [g.entry_free, g.entry_injective.eq_iff]
  exit_free o y := by simp [g.exit_free, g.exit_injective.eq_iff]

/-- From any entry of `g`, including those that are wired back, the value leaves `g.loop` as `k'` at the exit `o`. -/
def Leaves (g : Gadget (I ⊕ U) (O ⊕ U)) (e : I ⊕ U) (k : ℕ) (o : O) (k' : ℕ) : Prop :=
  g.loop.Passes (g.entry e, k) (g.exit (inl o), k')

section
variable {g : Gadget (I ⊕ U) (O ⊕ U)} {e : I ⊕ U} {i : I} {o : O} {u : U}

theorem Takes.leaves (h : g.Takes e k (inl o) k') : g.Leaves e k o k' :=
  Network.Passes.map (net' := g.loop.toNetwork) h id (fun _ => ⟨rfl, rfl⟩) fun _ _ => .inl

theorem Takes.again (h : g.Takes e k (inr u) k') (rest : g.Leaves (inr u) k' o k'') : g.Leaves e k o k'' :=
  (Network.Passes.map (net' := g.loop.toNetwork) h id (fun _ => ⟨rfl, rfl⟩) fun _ _ => .inl).wire (.inr ⟨u, rfl, rfl⟩) rest

theorem Leaves.takes (h : g.Leaves (inl i) k o k') : g.loop.Takes i k o k' := h

end

/-- Wires the exits of one gadget to the entries of another. -/
def andThen (g : Gadget I U) (h : Gadget U O) : Gadget I O :=
  ((g.beside h).select (.refl _) (Equiv.sumComm O U).toEmbedding).loop

@[inherit_doc] scoped infixr:60 " ≫ " => andThen

theorem Takes.andThen {g : Gadget I U} {h : Gadget U O} {i u o} (first : g.Takes i k u k') (second : h.Takes u k' o k'') :
    (g ≫ h).Takes i k o k'' :=
  Leaves.takes (Takes.again (u := u) (k' := k') (first.left (h := h)) (Takes.leaves (second.right (g := g))))

end Gadget

end SubgroupMembership
