import ConstantNoise.Simulation.Inputs
import ConstantNoise.Simulation.Simulator
import Shared.Probability.Part

/-!
# Reprogramming the random oracle

All that we use about the random oracle is that it keeps its law when some of its bits are drawn again.
-/

noncomputable section
namespace ConstantNoise
variable {μ : Law Hash} {B : ℕ}

/-- Replace `l` bits of one output, from the position `start` on. -/
def Hash.write (H : Hash) (f : Shake) (x : List F2) (start l : ℕ) (s : Tape) : Hash := fun f' x' i =>
  if f' = f ∧ x' = x ∧ start ≤ i ∧ i < start + l then s (i - start) else H f' x' i

/-- The change `T v`, for a uniform `v`, keeps the law `μ`. -/
def Keeps {Ω V : Type} [Finite V] [Nonempty V] (μ : Law Ω) (T : V → Ω → Ω) : Prop :=
  ∀ φ, μ.ex φ = (unif V).ex fun v => μ.ex fun ω => φ (T v ω)

/-- The oracle is uniform up to the length `B`, which is more than any input of the scheme has. -/
structure IsRandom (μ : Law Hash) (B : ℕ) : Prop where
  large : 2 ^ 27 ≤ B
  redraw : ∀ f x start l, x.length < B → start + l ≤ B → Keeps μ fun (v : Str l) H => H.write f x start l (tape v)

/-- The oracle of the game has this property, because the bits that are drawn again are a part of its uniform table. -/
theorem isRandom_randomOracle (large : 2 ^ 27 ≤ B) : IsRandom (randomOracle B) B := by
  classical
  refine ⟨large, fun f x start l short fits φ => ?_⟩
  let get (table : Shake → (l : Fin B) → Str l → Str B) : Str l := fun i =>
    table f ⟨x.length, short⟩ x.get ⟨start + i, by omega⟩
  let set (table : Shake → (l : Fin B) → Str l → Str B) (v : Str l) : Shake → (l : Fin B) → Str l → Str B :=
    fun f' l' y i => if f' = f ∧ List.ofFn y = x ∧ start ≤ i.val ∧ i.val < start + l then tape v (i - start) else table f' l' y i
  have part : _root_.IsPart get set := by
    refine ⟨fun table v => funext fun i => by simp [get, set], fun table => ?_, fun table v w => ?_⟩
    · funext f' ⟨l', hl⟩ y i
      refine ite_eq_right_iff.2 fun ⟨hf, hy, lo, hi⟩ => ?_
      cases List.ofFn_inj'.1 (hy.trans (List.ofFn_get x).symm)
      rw [tape_str, dite_eq_left (by omega), hf]
      simp only [get, Nat.add_sub_cancel' lo]
    · funext f' l' y i
      simp only [set]
      split_ifs <;> rfl
  rw [Law.ex_comm]
  conv_lhs => rw [randomOracle, part.law_eq]
  simp only [randomOracle, Law.ex_bind, ex_law]
  refine Law.ex_congr _ fun table => Law.ex_congr _ fun v => congrArg φ ?_
  funext f' x' i
  rw [Hash.write]
  by_cases hit : f' = f ∧ x' = x ∧ start ≤ i ∧ i < start + l
  · obtain ⟨rfl, rfl, lo, hi⟩ := hit
    rw [dite_eq_left short, tape_str, dite_eq_left (by omega)]
    simp [set, lo, hi]
  · rw [ite_eq_right hit]
    split_ifs
    · simp only [tape_str, set, List.ofFn_get, hit, ite_false]
    · rfl

namespace Keeps
variable {V V' X : Type} [Finite V] [Nonempty V] [Finite V'] [Nonempty V'] {T : V → Hash → Hash}

/-- The second change may depend on the values of the first, provided that it is made underneath it. -/
theorem comp {T' : V → V' → Hash → Hash} (h : Keeps μ T) (h' : ∀ v, Keeps μ (T' v)) :
    Keeps μ fun (p : V × V') H => T p.1 (T' p.1 p.2 H) := fun φ => by
  rw [h φ, ex_unif_pair]
  exact Law.ex_congr _ fun v => h' v _

theorem reindex (h : Keeps μ T) {e : V' → V} (uniform : law e = unif V) : Keeps μ fun v => T (e v) := fun φ =>
  (h φ).trans (ex_unif_comp uniform _).symm

/-- The change may depend on anything in the oracle that it leaves alone. -/
theorem adaptive {T : X → V → Hash → Hash} [Finite X] (h : ∀ x, Keeps μ (T x)) (g : Hash → X)
    (same : ∀ x v H, g (T x v H) = g H) : Keeps μ fun v H => T (g H) v H := fun φ => by
  classical
  let _ := Fintype.ofFinite X
  have split (ψ : X → Hash → ℝ) : (μ.ex fun H => ψ (g H) H) = ∑ x, μ.ex fun H => if g H = x then ψ x H else 0 := by
    simp [← Law.ex_sum]
  rw [split fun _ => φ, Law.ex_congr _ fun v => split fun x H => φ (T x v H), Law.ex_sum]
  refine Finset.sum_congr rfl fun x _ => (h x _).trans ?_
  simp only [same]

end Keeps

theorem mem_listOf {I : Type} [Finite I] (i : I) : i ∈ listOf I := by unfold listOf; simp

theorem nodup_listOf (I : Type) [Finite I] : (listOf I).Nodup := by unfold listOf; exact Finset.nodup_toList _

variable {β I : Type} [Format β] [Finite I] (H : Hash)

/-- Let the output for the use `u` begin with `v`. -/
def Hash.set (u : Use) (v : β) : Hash := H.write u.shake u.input 0 (bitLength β) (tape v)

/-- Let the output for each use `u i` begin with `v i`. -/
def Hash.program (u : I → Use) (v : I → β) : Hash := (listOf I).foldr (fun i H => H.set (u i) (v i)) H

theorem Hash.output_set {u u' : Use} (v : β) (h : u ≠ u') : (H.set u v).output u' = H.output u' :=
  funext fun _ => ite_eq_right fun e => h (Use.input_injective e.1 e.2.1).symm

theorem Hash.output_program {u : I → Use} (v : I → β) {u' : Use} (h : ∀ i, u i ≠ u') :
    (H.program u v).output u' = H.output u' := by
  unfold Hash.program
  induction listOf I with
  | nil => rfl
  | cons i l ih => exact (Hash.output_set _ _ (h i)).trans ih

theorem Hash.set_differs {S : Use → Prop} {u : Use} (v : β) (h : S u) (short : ∀ x, u = .chain x → bitLength β ≤ 1088) :
    (H.set u v).DiffersOnly H S := by
  refine ⟨fun _ _ no => funext fun _ => ite_eq_right fun e => no u h ⟨e.1, e.2.1⟩, fun x i hi => ?_⟩
  by_cases e : u = .chain x
  · exact ite_eq_right fun hit => absurd hit.2.2.2 (by have := short x e; omega)
  · rw [H.output_set v e]

variable {H} in
theorem Hash.DiffersOnly.program {H' : Hash} {S : Use → Prop} (h : H'.DiffersOnly H S) {u : I → Use} {v : I → β}
    (mem : ∀ i, S (u i)) (short : ∀ i x, u i = .chain x → bitLength β ≤ 1088) : (H'.program u v).DiffersOnly H S := by
  unfold Hash.program
  induction listOf I with
  | nil => exact h
  | cons i l ih => exact (Hash.set_differs _ _ (mem i) (short i)).trans ih

variable [LawfulFormat β]

theorem Hash.get_set (u : Use) (v : β) : (H.set u v).get u = v :=
  (ofBits_eq_iff _ _).2 fun i hi => ite_eq_left ⟨rfl, rfl, Nat.zero_le i, by omega⟩

theorem Hash.get_program {u : I → Use} (inj : Function.Injective u) (v : I → β) (i : I) : (H.program u v).get (u i) = v i := by
  unfold Hash.program
  have mem := mem_listOf i
  generalize listOf I = l at mem
  induction l with
  | nil => cases mem
  | cons j l ih =>
    by_cases e : i = j
    · rw [e]; exact Hash.get_set _ _ _
    · rw [List.foldr_cons, Hash.get, Hash.output_set _ _ (inj.ne (Ne.symm e))]
      exact ih ((List.mem_cons.1 mem).resolve_left e)

variable [Finite β] [Nonempty β]

theorem IsRandom.input_lt (random : IsRandom μ B) (u : Use) : u.input.length < B := by
  refine lt_of_lt_of_le ?_ random.large
  rw [u.length_input]
  cases u <;> norm_num [Use.inputLength]

theorem IsRandom.set (random : IsRandom μ B) (fits : bitLength β ≤ B) (u : Use) : Keeps μ fun (v : β) H => H.set u v := by
  have := (random.redraw u.shake u.input 0 (bitLength β) (random.input_lt u) (by omega)).reindex (law_reread (α := β) (by simp))
  simpa only [tape_reread (β := Str (bitLength β)) (α := β) (by simp), Hash.set] using this

/-- **Programming the oracle with uniform values leaves it uniform.** -/
theorem IsRandom.program (random : IsRandom μ B) (fits : bitLength β ≤ B) (u : I → Use) :
    Keeps μ fun (v : I → β) H => H.program u v := by
  classical
  unfold Hash.program
  have nodup := nodup_listOf I
  generalize listOf I = l at nodup
  induction l with
  | nil => exact fun φ => (Law.ex_const _ _).symm
  | cons i l ih =>
    obtain ⟨new, nodup⟩ := List.nodup_cons.1 nodup
    have others (v : I → β) (a : β) (H : Hash) :
        l.foldr (fun j H => H.set (u j) (Function.update v i a j)) H = l.foldr (fun j H => H.set (u j) (v j)) H :=
      List.foldr_ext _ _ _ fun j mem _ => by rw [Function.update_of_ne (ne_of_mem_of_not_mem mem new)]
    intro φ
    rw [← ex_unif_comp (law_update (K := fun _ : I => β) i), ex_unif_pair, Law.ex_comm, random.set fits (u i) φ]
    simp only [List.foldr_cons, Function.update_self, others]
    exact Law.ex_congr _ fun a => ih nodup _

/-- Every value of the scheme fits, except perhaps the stream for a secret set. -/
theorem IsRandom.fits (random : IsRandom μ B) {l : ℕ} (h : l ≤ 5000) : l ≤ B := by have := random.large; omega

end ConstantNoise
