import ApproximateObfuscation.Pseudorandom.Generator
import ApproximateObfuscation.Pseudorandom.Tree

/-!
# Pseudorandom functions from one-way functions (Section 3.1)

The paper cites this. The shared library has it against circuits, but not against attackers without advice, so we prove it by
reductions that use no advice. The steps are the usual ones: a generator that gains one bit (`Generator`), any number of bits
(`Stretch`), and the tree of seeds (`Tree`). Keys have polynomial length, where the paper scales them to `n` bits.
-/

namespace ApproximateObfuscation

open Complexity Cryptography Function

/-- Short data can be written as strings of one length, by padding their codes with zeros. -/
theorem exists_padded_code {X : ℕ → Type} [∀ n, Coded (X n)] (hX : Bounded enc X) :
    ∃ (l : ℕ → ℕ) (code : ∀ n, X n → Str (l n)), PTime enc l ∧ Efficient code ∧ ∀ n, Injective (code n) := by
  obtain ⟨b, hb, short⟩ := hX
  obtain ⟨l, hl, le⟩ := hb.exists_ptime
  refine ⟨l, fun n x i => if (encode x).getD i false = true then 1 else 0, hl, by efficient, fun n x x' eq => ?_⟩
  have padded (x : X n) : List.ofFn (fun i : Fin (l n) => (encode x).getD i false) =
      encode x ++ List.replicate (l n - (encode x).length) false := by
    have fits : (encode x).length ≤ l n := (codeLength_eq x).trans_le ((short n x).trans (le n))
    exact List.ext_getElem (by simp; omega) fun i _ _ => by grind
  have same (i : Fin (l n)) : (encode x).getD i false = (encode x').getD i false :=
    (by decide : ∀ b b' : Bool, (if b = true then 1 else 0 : F2) = (if b' = true then 1 else 0) → b = b') _ _ (congrFun eq i)
  exact enc_injective (Tree.word_append_inj ((padded x).symm.trans ((congrArg _ (funext same)).trans (padded x')))).1

/-- One-way functions give a pseudorandom function from any type of short inputs to any space of bit strings. -/
theorem OneWayFunctionsExist.prf {𝒜 : Attackers} (h : OneWayFunctionsExist 𝒜) (X Y : ℕ → Type) [∀ n, Coded (X n)]
    [∀ n, Finite (X n)] [∀ n, Coded (Y n)] [∀ n, Bits (Y n)] [∀ n, Coded (Idx (Y n))] [∀ n, AddCommGroup (Y n)]
    [∀ n, LinearBits (Y n)] [∀ n, Finite (Y n)] (hX : Bounded enc X) (hY : PSpace enc Y) :
    ∃ (a : ℕ → ℕ) (F : ∀ n, Str (a n) → X n → Y n), PTime enc a ∧ (Efficient fun n => uncurry (F n)) ∧
      𝒜.OracleIndist (fun n => law (F n)) fun n => unif (X n → Y n) := by
  obtain ⟨a, G, ha, efficient, secure⟩ := h.generator
  have oneBit : 𝒜.Generator G := ⟨efficient, secure⟩
  obtain ⟨double, hdouble⟩ := oneBit.into ha (Y := fun n => F2 → Str (a n)) (by ptime)
  obtain ⟨expand, hexpand⟩ := oneBit.into ha hY
  obtain ⟨l, code, hl, hcode, injective⟩ := exists_padded_code hX
  -- The value at `x` is the expansion of the seed at the leaf `code x`.
  refine ⟨a, fun n k x => expand n (descend (double n) 0 k (code n x)), ha, ?_, ?_⟩
  · have step := efficient_iff.1 hdouble.efficient
    unfold descend
    efficient [hexpand.efficient.call, hcode.call]
  have read : IsConstruction fun n (_ : Unit) (O : Str (l n) → Str (a n)) x => expand n (O (code n x)) :=
    ⟨⟨_, .const 1, fun n _ x => (HasQueries.query (code n x)).map (expand n)⟩,
      fun _ _ _ hF => by efficient [hexpand.efficient.call, hcode.call, hF.call₂]⟩
  refine .trans (((hdouble.leaves ha hl).bind (ζ := fun _ => .pure ()) (by efficient) read).congr (fun _ => rfl) fun n => ?_)
    (hexpand.tables ha hX (by efficient))
  exact (law_comp (law_coordinates (injective n)) fun O x => expand n (O x)).symm

end ApproximateObfuscation
