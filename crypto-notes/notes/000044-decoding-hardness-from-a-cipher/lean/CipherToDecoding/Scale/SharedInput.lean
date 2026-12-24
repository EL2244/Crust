import CipherToDecoding.Scale.Hidden

/-!
# The triangular hybrid for keys that share their input

Independent keys are used on one input, and the value under each key pads something that depends on the keys of higher
rank. A key of least rank then occurs only in its own value, which can be replaced by a uniform one. This frees the keys
of the next rank.
-/

namespace CipherToDecoding
open Complexity

variable {J K X Y : ℕ → Type} [∀ s, Fintype (J s)] [Few J] [∀ s, Bits (X s)] [∀ s, Bits (Y s)] [∀ s, Finite (Y s)]
  [∀ s, AddCommGroup (Y s)] [∀ s, LinearBits (Y s)] [Short Y]

/-- If `F k x` is pseudorandom given `x`, then so are its values under many keys, even when each is added to an easy
function `g` of the input that may depend on the keys of higher rank. -/
theorem Hidden.shared_triangular {μ : ∀ s, Law (X s)} {key : ∀ s, Law (K s)} {F : ∀ s, K s → X s → Y s}
    (h : Hidden fun s => (key s).bind fun k => (μ s).map fun x => (x, F s k x))
    (easy : ∀ k : ∀ s, K s, Easy fun s => F s (k s)) (rank : ∀ s, J s → ℕ) (g : ∀ s, (J s → K s) → J s → X s → Y s)
    (easy_g : ∀ (k : ∀ s, J s → K s) (j : ∀ s, J s), Easy fun s => g s (k s) (j s))
    (later : ∀ s j k k', (∀ i, rank s j < rank s i → k i = k' i) → g s k j = g s k' j) :
    Hidden fun s => ((key s).iid (J s)).bind fun k => (μ s).map fun x => (x, fun j => F s (k j) x + g s k j x) := by
  classical
  refine .of_alike_prod (π := μ) <| (Alike.hybrid rank
    (fun s U => ((key s).iid (J s)).bind fun k => ((unif (Y s)).iid (J s)).bind fun u => (μ s).map fun x =>
      (x, fun j => if j ∈ U then F s (k j) x + g s k j x else u j)) fun j U new least => ?_).congr
    (fun s => by simp [Law.bind_const]) fun s => Law.ext' fun φ => by
      simp only [Law.ex_bind, Law.ex_map, Law.ex_prod, Finset.notMem_empty, ite_false, Law.ex_const, unif_fun]
      exact Law.ex_comm _ _ _
  let fill (s) (k : J s → K s) (u : J s → Y s) (p : X s × Y s) : X s × (J s → Y s) :=
    (p.1, fun i => if i = j s then p.2 + g s k (j s) p.1 else if i ∈ U s then F s (k i) p.1 + g s k i p.1 else u i)
  have easy_fill (k : ∀ s, J s → K s) (u : ∀ s, J s → Y s) : Easy fun s => fill s (k s) (u s) := by
    refine Easy.id.fst.prodMk (.pi fun i => ?_)
    exact .cases (fun s => i s = j s) (Easy.id.snd.add ((easy_g k j).comp Easy.id.fst))
      (.cases (fun s => i s ∈ U s) (((easy fun s => k s (i s)).add (easy_g k i)).comp Easy.id.fst) (.const _))
  -- the values that are still real do not depend on the key of least rank
  have free (s k a i) (hi : rank s (j s) ≤ rank s i) : g s (Function.update k (j s) a) i = g s k i :=
    later s i _ _ fun l hl => Function.update_of_ne (by rintro rfl; omega) _ _
  refine (Alike.bind (fun s => ((key s).iid (J s)).prod ((unif (Y s)).iid (J s)))
    (f := fun s c => ((key s).bind fun k => (μ s).map fun x => (x, F s k x)).map (fill s c.1 c.2))
    (g := fun s c => ((((key s).bind fun k => (μ s).map fun x => (x, F s k x)).map Prod.fst).prod (unif (Y s))).map
      (fill s c.1 c.2))
    fun c _ => h.alike.map (easy_fill _ _)).congr (fun s => Law.ext' fun φ => ?_) fun s => Law.ext' fun φ => ?_
  all_goals simp only [Law.ex_bind, Law.ex_map, Law.ex_prod, Law.ex_const]
  · rw [Law.ex_pi_update (fun _ => key s) (j s)]
    refine Law.ex_congr _ fun k => (Law.ex_comm _ _ _).trans <| Law.ex_congr _ fun u => Law.ex_congr _ fun a =>
      Law.ex_congr _ fun x => congrArg (fun y => φ (x, y)) (funext fun i => ?_)
    by_cases hi : i = j s
    · simp [hi, free s k a (j s) le_rfl]
    · by_cases hU : i ∈ U s
      · simp [hi, hU, free s k a i (least s i hU)]
      · simp [hi, hU]
  · refine Law.ex_congr _ fun k => ?_
    rw [Law.ex_pi_update _ (j s)]
    refine Law.ex_congr _ fun u => (Law.ex_comm _ _ _).trans <| Law.ex_congr _ fun x =>
      (ex_unif_comp (law_add_right (g s k (j s) x)) _).symm.trans <|
        Law.ex_congr _ fun v => congrArg (fun y => φ (x, y)) (funext fun i => ?_)
    by_cases hi : i = j s <;> simp [hi, new s]

end CipherToDecoding
