import AverageThreeSum.Cost.Exponents
import AverageThreeSum.Definitions.Problems
import MerklePuzzles.Graphs.CliqueHypergraph
import MerklePuzzles.Models.Reading

/-!
# Between strings of bits and arrays of words

The statements write inputs and outputs as strings of bits, and the reductions keep them in arrays of words. For all
our types, each of the two forms is a local function of the other.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles

/-- The companion note 000076 writes values in the same way. -/
abbrev Written.same (X : Type) [Written X] : MerklePuzzles.Written X := ⟨Written.length X, Written.write⟩

attribute [local instance low] Written.same

variable [Scale] [Model] {X Y : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Stored (Y N)] [∀ N, Written (Y N)] {m : ℕ → ℕ}
  {a b : ℝ}

@[locality] theorem local_pair_mk {k : ℕ} {p : ∀ N, X N → Fin k × Fin k} {lt : ∀ N x, (p N x).1 < (p N x).2}
    (h : Local p) : Local fun N x => (⟨p N x, lt N x⟩ : Pair k) := h.recode fun _ _ => rfl

@[locality] theorem local_triple_mk {I : ∀ N, X N → Fin 3 → Fin (m N)}
    {lt : ∀ N x, I N x 0 < I N x 1 ∧ I N x 1 < I N x 2} (h : Local I) :
    Local fun N x => (⟨I N x, lt N x⟩ : Triple (m N)) := h.recode fun _ _ => rfl

/-- An element of `X` is written with `N ^ (a + o(1))` bits, and writing and reading it are local. -/
class Legible (X : ℕ → Type) [∀ N, Stored (X N)] [∀ N, Written (X N)] (a : outParam ℝ) : Prop where
  sized : Sized X a
  readable : Readable X a

theorem Legible.infer [h : Legible Y a] (le : a ≤ b := by exponents) : Legible Y b :=
  ⟨h.sized.mono le, h.readable.infer le⟩

/-- Writing `x` as `f x` is written, where `f` is local in both directions. -/
theorem Legible.comap (h : Legible Y a) (sized : Sized X a) (f : ∀ N, X N → Y N) (forth : Local f)
    (back : ∀ {Z : ℕ → Type} [∀ N, Stored (Z N)] (g : ∀ N, Z N → X N), (Local fun N z => f N (g N z)) → Local g) :
    @Legible _ _ X _ (fun N => ⟨_, fun x => Written.write (f N x)⟩) a :=
  letI (N : ℕ) : Written (X N) := ⟨_, fun x => Written.write (f N x)⟩
  ⟨sized, h.readable.known, h.readable.write.comp forth,
    back _ (h.readable.of_bits _ (fun _ _ _ => rfl) (Local.spelling (X := X)))⟩

variable [∀ N, Written (X N)]

instance : Legible (fun _ => Bool) 0 := ⟨inferInstance, (inferInstance : Readable (fun _ => Bool) 0)⟩

instance [Param m] : Legible (fun N => Bounded (m N)) 0 :=
  ⟨inferInstance, (inferInstance : Readable (fun N => MerklePuzzles.Bounded (m N)) 0)⟩

instance [hX : Legible X a] [hY : Legible Y b] : Legible (fun N => X N × Y N) (max a b) :=
  let ⟨_, _⟩ := hX
  let ⟨_, _⟩ := hY
  ⟨inferInstance, (inferInstance : Readable (fun N => X N × Y N) (max a b))⟩

instance [Param m] [Grows m b] [h : Legible X a] : Legible (fun N => Fin (m N) → X N) (b + a) :=
  let ⟨_, _⟩ := h
  ⟨inferInstance, (inferInstance : Readable (fun N => Fin (m N) → X N) (b + a))⟩

instance [h : Legible X a] : Legible (fun N => Option (X N)) a :=
  let ⟨_, _⟩ := h
  ⟨inferInstance, (inferInstance : Readable (fun N => Option (X N)) a)⟩

instance Legible.fin [Param m] : Legible (fun N => Fin (m N)) 0 := by
  have lt (N) (i : Fin (m N)) : i.val < m N - 1 + 1 := by omega
  have digits (N) (i : Fin (m N)) : MerklePuzzles.wires i = binaryDigits ⟨_, lt N i⟩ :=
    funext fun _ => Vector.getElem_ofFn ..
  exact ⟨inferInstance, KnownLength.infer (m := fun N => (m N - 1).size),
    (Local.binaryDigits (m := fun N => m N - 1) (Local.id.fin_val.fin_mk (lt := lt))).of_eq
      fun N i => (digits N i).symm,
    (Local.ofBits (m := fun N => m N - 1) (Local.spelling (X := fun N => Fin (m N)))).recode
      fun N ⟨i⟩ => congrArg Words.single ((congrArg Nat.ofBits (digits N i)).trans (ofBits_binaryDigits _))⟩

-- Instance search does not recognize `Fin` as `fun N => Fin N`.
instance : Legible Fin 0 := Legible.fin (m := fun N => N)

instance [Param m] [∀ N, NeZero (m N)] : Legible (fun N => ZMod (m N)) 0 :=
  (Legible.fin (m := m)).comap inferInstance (fun N (z : ZMod (m N)) => ⟨z.val, z.val_lt⟩)
    (Local.id.recode fun _ _ => rfl) fun _ h => h.recode fun _ _ => rfl

instance [h : Legible X a] (p : ∀ N, X N → Prop) : Legible (fun N => {x // p N x}) a :=
  have := h.sized
  h.comap (X := fun N => {x // p N x}) inferInstance (fun _ x => x.val) Local.id.subtype_val
    fun _ h => h.recode fun _ _ => rfl

instance (k : ℕ) [h : Legible X a] : Legible (fun N => Pair k → X N) a := by
  have := h.sized
  let square (N : ℕ) (w : Pair k → X N) (p p' : Fin k) : Option (X N) :=
    if h : p < p' then some (w ⟨(p, p'), h⟩) else none
  refine Legible.comap (Y := fun N => Fin k → Fin k → Option (X N)) .infer .infer square (by unfold square; locality)
    fun g hg => ?_
  have entry (N w) (t : Pair k) : square N w t.val.1 t.val.2 = some (w t) := dite_eq_left t.2
  exact .table (((((hg.comp Local.id.fst).app Local.id.snd.subtype_val.fst).app Local.id.snd.subtype_val.snd).get
    (present := fun N (p : _ × Pair k) => by rw [entry]; rfl)).of_eq fun N p => by simp only [entry, Option.get_some])

end AverageThreeSum
