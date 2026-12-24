import SumOfPermutations.Programming.Monomials
import SumOfPermutations.Simulator

/-!
# The simulator's data

The table is an array of entries, for drawing a uniform one, together with an index that maps each query to the first
entry that answers it. Adding an entry writes to the index in three places.
-/

noncomputable section
namespace SumOfPermutations
open Family (G K)
open Sim Function
variable {ι : Type 1} [Family ι]

/-- What a program has to be able to do in a family of graphs. -/
class ProgrammableGraph (Γ : ι → Graph) where
  dataV : Data fun i => (Γ i).V
  dataZ : Data fun i => (Γ i).Z
  dataX : Data fun i => (Γ i).X
  dataY : Data fun i => (Γ i).Y
  card_X : ∀ i, Fintype.card (Γ i).X = Fintype.card (G i)
  defaults : Elementary fun i (_ : Unit) => ((default, default, default) : (Γ i).X × (Γ i).V × (Γ i).Z)
  mate : Elementary fun i (p : (Γ i).V × (Γ i).Z) => (Γ i).mate p.1 p.2
  color : Elementary fun i => (Γ i).color
  isColor : Elementary fun i y => decide ((Γ i).value ((Γ i).color y) = y)
  drawV : Drawable fun i (_ : Unit) => unif (Γ i).V
  drawX : Drawable fun i (_ : Unit) => unif (Γ i).X
  drawY : Drawable fun i (_ : Unit) => unif (Γ i).Y
  /-- Inputs and vertices as addresses in the index. -/
  inputAddress : ∀ i, (Γ i).X → G i
  vertexAddress : ∀ i, (Γ i).V → Fin 2 × G i
  addresses_injective : ∀ i, Injective (inputAddress i) ∧ Injective (vertexAddress i)
  addresses : Elementary inputAddress ∧ Elementary vertexAddress

attribute [instance_reducible, instance] ProgrammableGraph.dataV ProgrammableGraph.dataZ ProgrammableGraph.dataX
  ProgrammableGraph.dataY

variable {Γ : ι → Graph} [graph : ProgrammableGraph Γ] {A : ι → Type} [Data A]
  {x : ∀ i, A i → (Γ i).X} {v : ∀ i, A i → (Γ i).V} {z : ∀ i, A i → (Γ i).Z}

theorem Elementary.defaults : Elementary fun i (_ : A i) => ((default, default, default) : (Γ i).X × (Γ i).V × (Γ i).Z) :=
  graph.defaults.comp (.const ())

theorem Elementary.mate (hv : Elementary v) (hz : Elementary z) : Elementary fun i a => (Γ i).mate (v i a) (z i a) :=
  graph.mate.comp (hv.pair hz)

/-! ## Entries, queries and unknowns -/

def entryCode (i : ι) (e : Entry (Γ i)) : (Γ i).X × (Γ i).V × (Γ i).Z := (e.input, e.vertex, e.color)

def askCode (i : ι) : Ask (Γ i) → Bool × (Γ i).X × (Γ i).V
  | .forward x => (true, x, default)
  | .inverse y => (false, default, y)

def unknownCode (i : ι) : Unknown (Γ i) → Bool × (Γ i).V × (Γ i).Z
  | .inl v => (true, v, default)
  | .inr z => (false, default, z)

instance Data.entry : Data fun i => Entry (Γ i) := .via entryCode
instance Data.ask : Data fun i => Ask (Γ i) := .via askCode
instance Data.unknown : Data fun i => Unknown (Γ i) := .via unknownCode

variable {e : ∀ i, A i → Entry (Γ i)} {q : ∀ i, A i → Ask (Γ i)}

namespace Elementary

theorem entry (hx : Elementary x) (hv : Elementary v) (hz : Elementary z) :
    Elementary fun i a => Entry.mk (x i a) (v i a) (z i a) :=
  encode entryCode (hx.pair (hv.pair hz))

theorem input (h : Elementary e) : Elementary fun i a => (e i a).input := (decode entryCode h).fst
theorem vertex (h : Elementary e) : Elementary fun i a => (e i a).vertex := (decode entryCode h).snd.fst
theorem color (h : Elementary e) : Elementary fun i a => (e i a).color := (decode entryCode h).snd.snd

theorem forward (h : Elementary x) : Elementary fun i a => Ask.forward (x i a) :=
  encode askCode ((const true).pair (h.pair defaults.snd.fst))

theorem inverse (h : Elementary v) : Elementary fun i a => Ask.inverse (v i a) :=
  encode askCode ((const false).pair (defaults.fst.pair h))

theorem inl (h : Elementary v) : Elementary fun i a => (.inl (v i a) : Unknown (Γ i)) :=
  encode unknownCode ((const true).pair (h.pair defaults.snd.snd))

theorem inr (h : Elementary z) : Elementary fun i a => (.inr (z i a) : Unknown (Γ i)) :=
  encode unknownCode ((const false).pair (defaults.snd.fst.pair h))

end Elementary

instance : Blank fun i => Entry (Γ i) := ⟨fun _ => default, .encode entryCode .defaults⟩
instance : Blank fun i => Unknown (Γ i) := ⟨_, .inl Elementary.defaults.snd.fst⟩

/-! ## The table -/

/-- The place of a query in the index. -/
def address (i : ι) : Ask (Γ i) → ℕ × G i
  | .forward x => (2, graph.inputAddress i x)
  | .inverse y => ((graph.vertexAddress i y).1, (graph.vertexAddress i y).2)

theorem address_injective (i : ι) : Injective (address (Γ := Γ) i) := by
  rintro (x | y) (x' | y') same <;> obtain ⟨number, element⟩ := Prod.mk.inj same
  · rw [(graph.addresses_injective i).1 element]
  · omega
  · omega
  · rw [(graph.addresses_injective i).2 (Prod.ext (Fin.ext number) element)]

open Classical in
def index (i : ι) (T : List (Entry (Γ i))) (n : ℕ) (g : G i) : Option (Entry (Γ i)) :=
  T.find? fun e => ∃ a, e.Answers a ∧ (n, g) = address i a

open Classical in
/-- Write `e` at the address `p`, unless something is there already. -/
def note {E H : Type} (e : E) (p : ℕ × H) (t : ℕ → H → Option E) : ℕ → H → Option E :=
  update t p.1 (update (t p.1) p.2 (some ((t p.1 p.2).getD e)))

theorem index_append (i : ι) (T : List (Entry (Γ i))) (e : Entry (Γ i)) :
    index i (T ++ [e]) = note e (address i (.forward e.input)) (note e (address i (.inverse e.vertex))
      (note e (address i (.inverse ((Γ i).mate e.vertex e.color))) (index i T))) := by
  classical
  have apply_note (p : ℕ × G i) (t n g) : note e p t n g = (t n g).or (if (n, g) = p then some e else none) := by
    obtain ⟨n', g'⟩ := p
    by_cases hn : n = n' <;> by_cases hg : g = g' <;> simp [note, hn, hg]
  have three (P : Ask (Γ i) → Prop) : (∃ a, e.Answers a ∧ P a) ↔
      P (.forward e.input) ∨ P (.inverse e.vertex) ∨ P (.inverse ((Γ i).mate e.vertex e.color)) := by
    refine ⟨?_, by rintro (h | h | h) <;> exact ⟨_, by simp, h⟩⟩
    rintro ⟨x | y, answers, h⟩
    · exact .inl (answers ▸ h)
    · obtain rfl | rfl := Graph.mem_edge.1 answers <;> simp [h]
  funext n g
  simp only [apply_note, index, List.find?_append, Option.or_assoc, List.find?_singleton, decide_eq_true_eq, three]
  congr 1
  split_ifs <;> first | rfl | tauto

def tableCode (i : ι) (T : List (Entry (Γ i))) : ℕ × (ℕ → Entry (Γ i)) × (ℕ → G i → Option (Entry (Γ i))) :=
  (T.length, (T.getD · default), index i T)

instance (priority := high) Data.table : Data fun i => List (Entry (Γ i)) := .via tableCode

variable {T : ∀ i, A i → List (Entry (Γ i))}

namespace Elementary

protected theorem address (h : Elementary q) : Elementary fun i a => address i (q i a) :=
  have code := decode askCode h
  have vertex := graph.addresses.2.comp code.snd.snd
  (Elementary.ite (dec := fun _ _ => instDecidableEqBool _ _) (code.fst.same (const true))
    ((nat 2).pair (graph.addresses.1.comp code.snd.fst)) ((vertex.fst.switch fun side => nat side.val).pair vertex.snd)).congr
    fun i a => by cases q i a <;> rfl

theorem emptyTable : Elementary fun i (_ : A i) => ([] : List (Entry (Γ i))) :=
  encode tableCode ((nat 0).pair (blank.newByNumber.pair Elementary.none.newByElement.newByNumber))

theorem length (h : Elementary T) : Elementary fun i a => (T i a).length := (decode tableCode h).fst

protected theorem lookup (h : Elementary T) (hq : Elementary q) : Elementary fun i a => lookup (T i a) (q i a) :=
  (((decode tableCode h).snd.snd.readNumber hq.address.fst).readElement hq.address.snd).congr fun i a => by
    simp [tableCode, index, lookup, (address_injective i).eq_iff]

protected theorem isUsed (h : Elementary T) (hv : Elementary v) : Elementary fun i a => isUsed (T i a) (v i a) :=
  (h.lookup hv.inverse).isSome

theorem append (h : Elementary T) (he : Elementary e) : Elementary fun i a => T i a ++ [e i a] := by
  have write {p : ∀ i, A i → ℕ × G i} {t : ∀ i, A i → ℕ → G i → Option (Entry (Γ i))} (hp : Elementary p) (ht : Elementary t) :
      Elementary fun i a => note (e i a) (p i a) (t i a) :=
    ht.writeNumber hp.fst
      ((ht.readNumber hp.fst).writeElement hp.snd (((ht.readNumber hp.fst).readElement hp.snd).getD he).some)
  have code := decode tableCode h
  refine encode tableCode (((code.fst.add_const 1).pair ((code.snd.fst.writeNumber code.fst he).pair
    (write he.input.forward.address (write he.vertex.inverse.address
      (write (he.vertex.mate he.color).inverse.address code.snd.snd))))).congr fun i a => ?_)
  refine Prod.ext List.length_append (Prod.ext (funext fun j => ?_) (index_append ..))
  simp only [tableCode, update_apply]
  grind

end Elementary

protected theorem Drawable.randomEntry (h : Elementary T) : Drawable fun i a => randomEntry (T i a) :=
  (upTo (h.length.sub (.nat 1))).map (f := fun i a j => (T i a).getD j default)
    (((Elementary.decode tableCode h).snd.fst.comp Elementary.id.fst).readNumber Elementary.id.snd)

/-! ## One table for each key -/

/-- Something by which a program can index its tables: a key, or nothing at all. -/
class Keys (Key : ι → Type) [Data Key] where
  tables (B : ι → Type) [Data B] : Data fun i => Key i → B i
  new (B : ι → Type) [Data B] : Elementary fun i (b : B i) (_ : Key i) => b
  read (B : ι → Type) [Data B] : Elementary fun i (p : (Key i → B i) × Key i) => p.1 p.2
  write (B : ι → Type) [Data B] :
    Elementary fun i (p : (Key i → B i) × Key i × B i) => @update _ _ (Classical.decEq _) p.1 p.2.1 p.2.2

instance : Keys fun i : ι => K i where
  tables _ _ := .byKey
  new _ _ := Elementary.id.newByKey
  read _ _ := Elementary.id.fst.readKey Elementary.id.snd
  write _ _ := Elementary.id.fst.writeKey Elementary.id.snd.fst Elementary.id.snd.snd

instance : Keys fun _ : ι => Unit where
  tables B _ := .via fun i (t : Unit → B i) => t ()
  new B _ := .encode (fun i (t : Unit → B i) => t ()) .id
  read B _ := letI := Data.via fun i (t : Unit → B i) => t (); .decode (fun i (t : Unit → B i) => t ()) Elementary.id.fst
  write B _ := letI := Data.via fun i (t : Unit → B i) => t ()
    .encode (fun i (t : Unit → B i) => t ()) (Elementary.id.snd.snd.congr fun _ _ => dite_eq_left rfl)

attribute [instance_reducible, instance low] Keys.tables
variable {Key : ι → Type} [Data Key] [Keys Key]

def memoryCode (i : ι) (m : Memory (Γ i) (Key i)) : (Key i → List (Entry (Γ i))) × ℕ × ℕ := (m.tables, m.trials, m.calls)

instance Data.memory : Data fun i => Memory (Γ i) (Key i) := .via memoryCode

end SumOfPermutations
