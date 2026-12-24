import Witness.CodeFormats

/-! # Broken routines under the texts

One routine is replaced, and the others are arbitrary. -/
namespace HashToGroup.Code.Cases
open Standards Sp800186 Isa

/-- `F`, but for the routine with this full name. -/
def replace (B : Build) (F : Calls) (name : String) : Calls :=
  ⟨fun i => if i = B.names.idxOf name then fun _ => .replicate 66 (ones - 1) else F.fn i, F.pre⟩

theorem lib_replace (B : Build) (F f) :
    B.lib (replace B F s!"fastp{B.curve}_{f}_{B.suffix}") f = fun _ => .replicate 66 (ones - 1) := if_pos rfl
theorem own_replace (B : Build) (F f) : B.own (replace B F s!"p{B.curve}_{f}") f = fun _ => .replicate 66 (ones - 1) := if_pos rfl

instance {m a} : Decidable (B384.mag m a) := by unfold B384; dsimp only; infer_instance
instance {a} : Decidable (B384.loose a) := by unfold B384; dsimp only; infer_instance
instance {a} : Decidable (B384.plain a) := by unfold B384; dsimp only; infer_instance
instance {m a} : Decidable (B521.mag m a) := by unfold B521; dsimp only; infer_instance
instance {a} : Decidable (B521.loose a) := by unfold B521; dsimp only; infer_instance
instance {a} : Decidable (B521.plain a) := by unfold B521; dsimp only; infer_instance

macro "fails " t:term : tactic => `(tactic|
  (have := $t; simp only [lib_replace, own_replace, show B384.radix = 64 from rfl, show B521.radix ≠ 64 by decide, if_true, if_false] at this
   revert this; decide +kernel))

macro "library_fails " B:ident : tactic => `(tactic|
  (simp only [List.forall_mem_cons]
   refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
     nofun⟩
   · fails h.mul []
   · fails h.sqr []
   · fails h.add [] 0 0
   · fails h.diff [] 0
   · fails h.is_zero []
   · fails h.to_words []
   · fails h.from_words []
   · fails h.from_bytes [] (.replicate (Build.L $B) 0)
   · fails h.to_bytes (.replicate (Build.n $B) 0 ++ [ones]) (.replicate _ 0)))

theorem library_384 (F : Calls) : ∀ f ∈ ["fe_mul", "fe_sqr", "fe_add", "fe_sub", "fe_is_zero", "fe_tighten", "fe_from_words",
    "words_from_bytes", "words_to_bytes"], ¬Library B384 (replace B384 F s!"fastp{B384.curve}_{f}_{B384.suffix}") P384.p := by
  library_fails B384

theorem library_521 (F : Calls) : ∀ f ∈ ["fe_mul", "fe_sqr", "fe_add", "fe_sub", "fe_is_zero", "fe_to_words", "fe_from_words",
    "words_from_bytes", "words_to_bytes"], ¬Library B521 (replace B521 F s!"fastp{B521.curve}_{f}_{B521.suffix}") P521.p := by
  library_fails B521

theorem symbols_384 (F : Calls) : ∀ f ∈ ["is_square", "is_square2", "invert_is_square"],
    ¬Symbols B384 (replace B384 F s!"p{B384.curve}_{f}") P384.p := by
  simp only [List.forall_mem_cons]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, nofun⟩
  · fails h.one []
  · fails h.two []
  · obtain ⟨c, _, h, -⟩ := h.inv [] (by decide +kernel)
    rw [own_replace] at h; revert c; decide +kernel

/-- No format of pairs excuses them. -/
theorem runs_384 (F : Calls) (Q : Pairs P384.p) : ∀ f ∈ ["run_sqr", "pair_load"], ¬Runs B384 (replace B384 F s!"p{B384.curve}_{f}") Q := by
  simp only [List.forall_mem_cons]
  refine ⟨fun h => ?_, fun h => ?_, nofun⟩
  · fails h.sqr [0, 0, 0, 0, 0, 0, 1] 1
  · have a := (h.load [0] trivial trivial).2
    have b := (h.load [1] trivial trivial).2
    rw [own_replace] at a b
    exact absurd (a.symm.trans b) (by decide +kernel)

end HashToGroup.Code.Cases
