import ApproximateObfuscation.Pseudorandom.Stretch
import ApproximateObfuscation.Pseudorandom.Tables

/-!
# The tree of Goldreich, Goldwasser and Micali

A generator that doubles its seed gives a seed to every node of a binary tree, and the seeds at the leaves form a pseudorandom
function. In hybrid `i`, the seeds at depth `i` are uniform and independent.
-/

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography Function

variable {𝒜 : Attackers}

/-- **The hybrid argument for oracles.** One construction turns `μ` into hybrid `i`, and `ν` into hybrid `i + 1`. -/
theorem Attackers.OracleIndist.hybrid {Q R X Y : ℕ → Type} [∀ n, Coded (Q n)] [∀ n, Coded (R n)] [∀ n, Coded (X n)]
    [∀ n, Coded (Y n)] {μ ν : ∀ n, Law (Q n → R n)} (h : 𝒜.OracleIndist μ ν) (H : ∀ n, ℕ → Law (X n → Y n)) {t : ℕ → ℕ}
    (ht : PTime enc t) {C : ∀ n, Fin (t n) → (Q n → R n) → X n → Y n} (hC : IsConstruction C) {default : ∀ n, Y n}
    (hdefault : PTime enc default) (left : ∀ n (i : Fin (t n)), H n i = (μ n).map (C n i))
    (right : ∀ n (i : Fin (t n)), H n (i + 1) = (ν n).map (C n i)) :
    𝒜.OracleIndist (fun n => H n 0) fun n => H n (t n) := fun e he D hD => by
  obtain ⟨pick, N, hpick, hN, eq⟩ := exists_picker (Listed.fin ht)
  have picked : IsConstruction fun n (o : Option (Fin (t n))) O x => o.elim (default n) (C n · O x) := by
    refine ⟨hC.few.imp fun _ => .imp_right fun calls n o x => ?_, fun K _ F hF => ?_⟩
    · cases o
      exacts [.const _, calls ..]
    · have run : PTime (ext enc fun n => (Fin (t n) × K n) × X n) fun p => C p.1 p.2.1.1 (F p.1 p.2.1.2) p.2.2 :=
        efficient_iff.1 (hC.fast K F hF)
      efficient
  refine ((h e he _ (hD.comp he (samplable_iff.2 hpick) picked)).poly_mul (polyBounded_of_pbound hN)).congr
    fun n => Eq.symm ((Finset.sum_range_sub' (fun i => (H n i).ex fun O => (D n O).pr (· = 1)) (t n)).symm.trans ?_)
  rw [Finset.sum_range, eq, gap_bind]
  refine congrArg _ (Law.ex_congr _ fun o => ?_)
  cases o <;> [simp [gap]; (rw [Option.elim_some, left, right]; rfl)]

section OneLength
variable {K : Type} {l : ℕ} (G : K → F2 → K)

/-- The seed at the leaf `x`, if its ancestor at depth `i` has the seed `k`. -/
def descend (i : ℕ) (k : K) (x : Str l) : K := ((List.ofFn x).drop i).foldl G k

/-- The ancestor of the leaf `x` at depth `i` is named by the first `i` bits of `x`, followed by zeros. -/
def ancestor (i : ℕ) (x : Str l) : Str l := fun j => if j < i then x j else 0

theorem descend_eq (i : Fin l) (k : K) (x : Str l) : descend G i k x = descend G (i + 1) (G k (x i)) x := by
  rw [descend, List.drop_eq_getElem_cons (by simp), List.foldl_cons, List.getElem_ofFn]
  rfl

/-- A uniform pair of seeds for each node at one depth is a uniform seed for each node at the next. -/
theorem law_children [Finite K] [Nonempty K] (i : Fin l) :
    (law fun (O : Str l → K) x => O (ancestor (i + 1) x)) = law fun (O : Str l → F2 → K) x => O (ancestor i x) (x i) := by
  have injective : Injective fun y : Str l => (update y i 0, y i) :=
    LeftInverse.injective (g := fun p => update p.1 i p.2) fun y => by simp
  have parent (x : Str l) : (update (ancestor (i + 1) x) i 0, ancestor (i + 1) x i) = (ancestor i x, x i) :=
    Prod.ext (update_eq_iff.2 ⟨by simp [ancestor], fun j ne => if_congr (by omega) rfl rfl⟩) (by simp [ancestor])
  rw [← law_comp (law_coordinates injective), ← law_equiv (Equiv.curry (Str l) F2 K)]
  simp only [parent]
  rfl

end OneLength

/-- A table of independent outputs of a generator looks uniform. -/
theorem Attackers.Generator.tables {a : ℕ → ℕ} {X Y : ℕ → Type} [∀ n, Coded (X n)] [∀ n, Finite (X n)] [∀ n, Coded (Y n)]
    [∀ n, Finite (Y n)] [∀ n, Nonempty (Y n)] {G : ∀ n, Str (a n) → Y n} (h : 𝒜.Generator G) (ha : PTime enc a)
    (hX : Bounded enc X) (hY : Samplable fun n => unif (Y n)) :
    𝒜.OracleIndist (fun n => law fun (O : X n → Str (a n)) x => G n (O x)) fun n => unif (X n → Y n) :=
  (h.secure.tables (by efficient [h.efficient.call]) hY hX).congr (fun n => law_pi_eq_pi fun _ => G n) fun _ => unif_fun ..

/-- **The seeds at the leaves look like a random function.** -/
theorem Attackers.Generator.leaves {a l : ℕ → ℕ} {G : ∀ n, Str (a n) → F2 → Str (a n)} (h : 𝒜.Generator G)
    (ha : PTime enc a) (hl : PTime enc l) :
    𝒜.OracleIndist (fun n => law (descend (G n) 0)) fun n => unif (Str (l n) → Str (a n)) := by
  have hG := efficient_iff.1 h.efficient
  have below : IsConstruction fun n (i : Fin (l n)) (O : Str (l n) → F2 → Str (a n)) x =>
      descend (G n) (i + 1) (O (ancestor i x) (x i)) x := by
    refine ⟨⟨_, .const 1, fun n i x => (HasQueries.query (ancestor i x)).map
      fun children : F2 → Str (a n) => descend (G n) (i + 1) (children (x i)) x⟩, fun K _ F hF => ?_⟩
    have hF : PTime (ext enc fun n => K n × Str (l n)) fun p => F p.1 p.2.1 p.2.2 := efficient_iff.1 hF
    unfold descend ancestor
    efficient
  refine ((h.tables ha (X := fun n => Str (l n)) (by ptime) (by efficient)).hybrid
    (fun n i => law fun (O : Str (l n) → Str (a n)) x => descend (G n) i (O (ancestor i x)) x) hl below
    (default := fun _ _ => 0) (by ptime) (fun n i => law_congr fun O => funext fun x => descend_eq ..)
    fun n i => law_comp_congr (law_children i) fun seed x => descend (G n) (i + 1) (seed x) x).congr (fun n => ?_) fun n => ?_
  · rw [law, law, unif_fun (Str (l n))]
    exact congrArg (·.map (descend (G n) 0)) (Law.pi_map_apply (fun _ : Str (l n) => unif (Str (a n))) fun _ => 0).symm
  · have leaf (x : Str (l n)) : ancestor (l n) x = x := funext fun j => ite_eq_left j.2
    have arrived (k) (x : Str (l n)) : descend (G n) (l n) k x = k := by rw [descend, List.drop_of_length_le (by simp)]; rfl
    simp only [leaf, arrived, law_id]

end ApproximateObfuscation
