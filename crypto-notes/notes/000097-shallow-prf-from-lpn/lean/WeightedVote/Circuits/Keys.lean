import WeightedVote.Circuits.Inputs
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Cryptography.Definitions.Algorithms
import Shared.Probability.Uniform

/-!
# Keyed functions in explicit `NC¹`

A key that is made of tables of bits can be laid out as a string. And a function with explicit circuits can be computed in
polynomial time, so the definition leaves no room for advice.
-/

noncomputable section
namespace WeightedVote
open Complexity Cryptography Function

/-- The same random function, with a string for its key. -/
theorem ExplicitNC1.exists_string_keys {K : ℕ → Type} [∀ N, Finite (K N)] [∀ N, AddCommGroup (K N)] [∀ N, Bits (K N)]
    [∀ N, LinearBits (K N)] [∀ N, Coded (Idx (K N))] {F : ∀ N, K N → Str N → F2} (h : ExplicitNC1 fun N => uncurry (F N))
    (hK : Listed enc fun N => Idx (K N)) : ∃ (k : ℕ → ℕ) (G : ∀ N, Str (k N) → Str N → F2),
      PolyTime k ∧ ExplicitNC1 (fun N => uncurry (G N)) ∧ ∀ N, law (G N) = law (F N) := by
  obtain ⟨layout, -, hlayout, -⟩ := hK.exists_isRenaming
  refine ⟨fun N => len (K N), fun N key => F N ((layout N).symm key), (PTime.len hK).polyTime, ?_,
    fun N => law_equiv (layout N).symm (F N)⟩
  exact (h.shallow.of_parts (fun N (q : Str (len (K N)) × Str N) => ((layout N).symm q.1, q.2))
    ((hlayout.comp UProj.id.fst).prodMk UProj.id.snd)).explicitNC1 (by ptime)

variable {k : ℕ → ℕ} {F : ∀ N, Str (k N) → Str N → F2}

/-- A Turing machine computes the function in polynomial time. -/
theorem ExplicitNC1.efficient (h : ExplicitNC1 fun N => uncurry (F N)) (hk : PolyTime k) :
    Efficient fun N => uncurry (F N) := by
  have := hk.ptime
  have test : PDec (ext enc fun N => Str (k N) × Str N) fun p => uncurry (F p.1) p.2 = 1 :=
    (h.shallow.pull (e' := ext enc fun N => Str (k N) × Str N) Sigma.fst ptree_ext).pdec (by ptime) (by ptime)
      (fun p => p.2) (by ptime)
  exact PTime.polyTime <| (PTime.ite test (.const (1 : F2)) (.const 0)).congr fun _ => F2.eq_ite _

/-- So a reduction can compute it with polynomially many gates. -/
theorem ExplicitNC1.hasCirc (h : ExplicitNC1 fun N => uncurry (F N)) (hk : PolyTime k) :
    ∃ c, ∀ N ≥ 2, HasCirc (uncurry (F N)) (N ^ c) := by
  have := hk.ptime
  obtain ⟨s, hs, circ⟩ := PTime.hasCirc (e := enc) (f := fun N => uncurry (F N)) (PolyTime.ptime (h.efficient hk))
    (by ptime) (by ptime)
  obtain ⟨c, le⟩ := (hs.pull (e' := sub enc (2 ≤ ·)) Subtype.val ptree_sub).exists_le_pow Subtype.property
  exact ⟨c, fun N two => (circ N).mono (le ⟨N, two⟩)⟩

end WeightedVote
