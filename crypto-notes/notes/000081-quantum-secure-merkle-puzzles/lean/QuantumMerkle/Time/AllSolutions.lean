import QuantumMerkle.Time.Parties

/-!
# A program that prints all solutions

The parties use Wagner's algorithm inside `Solve`. Here it is a program of its own, which reads the targets, asks for the
whole table in one batch, and prints the list at the root. The algorithm and its cost are in `Wagner`, so only the input and
the output are left to do.
-/

noncomputable section
namespace QuantumMerkle
open Complexity Complexity.WordRAM Cryptography Time

namespace Time

/-! ## Reading the targets -/

section
variable {K : Type} {n : ℕ}

theorem length_toList (s : Targets K n) : s.toList.length + 1 = 2 ^ n := by
  induction s with
  | leaf => rfl
  | node _ _ ih =>
    have := ih false
    have := ih true
    rw [Targets.toList, List.length_append, List.length_cons]
    omega

/-- The place, from left to right, of the target of node `u` at height `h + 1`. -/
def place (h u : ℕ) : ℕ := u * 2 ^ (h + 1) + (2 ^ h - 1)

/-- A subtree is recovered from any sequence `l` that has its targets in their places. -/
theorem targetsBelow_place (l : ℕ → K) {v : ℕ} {s : Targets K n}
    (agree : ∀ i x, s.toList[i]? = some x → l (v * 2 ^ n + i) = x) : targetsBelow (fun h u => l (place h u)) n v = s := by
  induction s generalizing v with
  | leaf => rfl
  | @node n a child ih =>
    have length := length_toList (child false)
    refine congrArg₂ _ (agree _ _ (by simp [Targets.toList, ← length])) (funext fun side => ih side fun i x eq => ?_)
    refine (congrArg l (by ring)).trans (agree (side.toNat * 2 ^ n + i) x ?_)
    cases side <;> simp only [Targets.toList, Bool.toNat_false, Bool.toNat_true] <;> grind

/-- A list is the beginning of an array that it has been copied into. -/
theorem take_copy (l : List K) (le : l.length ≤ n) (blank : K) :
    (List.ofFn fun i : Fin n => l[i.val]?.getD blank).take l.length = l :=
  List.ext_getElem (by simpa using le) fun i _ lt => by simp [lt]

end

namespace Size
variable (p : Size) {n : ℕ}

/-- Labels, one after another. -/
def writeLabels (x : Fin n → p.setup.Label) : Str (n * p.ℓ) := fun i => p.ofDigits.symm (x i.divNat) i.modNat

theorem bits_writeLabels (x : Fin n → p.setup.Label) :
    bits (p.writeLabels x) = (List.ofFn x).flatMap fun y => bits (p.ofDigits.symm y) := by
  rw [← List.flatMap_map p.ofDigits.symm bits, List.map_ofFn, flatMap_bits]
  rfl

/-- Label number `i` of such a string. -/
def readLabel (s : Str (n * p.ℓ)) (i : ℕ) : p.setup.Label :=
  if lt : i < n then p.ofDigits fun j => s (Fin.mkDivMod ⟨i, lt⟩ j) else 0

/-- The target vector that a string of `k - 1` labels lists from left to right. -/
def readTargets (s : Str ((leaves p.ℓ - 1) * p.ℓ)) : Targets p.setup.Label (depth p.ℓ) :=
  targetsBelow (fun h u => p.readLabel s (place h u)) _ 0

theorem exists_string (s : Targets p.setup.Label (depth p.ℓ)) :
    ∃ string, bits string = (s.toList.flatMap fun y => bits (p.ofDigits.symm y)) ∧ p.readTargets string = s := by
  have length : s.toList.length = leaves p.ℓ - 1 := Nat.eq_sub_of_add_eq (length_toList s)
  refine ⟨p.writeLabels fun i => s.toList[i.val]?.getD 0, ?_, targetsBelow_place _ fun i x eq => ?_⟩
  · rw [bits_writeLabels, (List.take_of_length_le (by simp [length])).symm.trans (take_copy s.toList length.le 0)]
  · have lt : i < leaves p.ℓ - 1 := length ▸ (List.getElem?_eq_some_iff.1 eq).1
    simp [readLabel, writeLabels, lt, eq]

end Size

namespace Known
variable {Γ : Type} [Stored Γ] {p : Γ → Size} (hp : Known p) {n i : Γ → ℕ}
include hp

theorem writeLabels {x : ∀ a, Fin (n a) → (p a).setup.Label} (hn : Quick n) (hx : Accessible x) :
    Accessible fun a => (p a).writeLabels (x a) :=
  .flatten (f := fun a i => (p a).ofDigits.symm (x a i)) hn hp.ℓ.quick
    (.lam hn (.ofArray hp.weaken.ℓ.quick (hp.weaken.digits hx.entry.quick)))

theorem readLabel {s : ∀ a, Str (n a * (p a).ℓ)} (hn : Quick n) (hs : Accessible s) (hi : Quick i) :
    Quick fun a => (p a).readLabel (s a) (i a) :=
  have labels : Accessible fun a (i : Fin (n a)) => (p a).ofDigits fun j => s a (Fin.mkDivMod i j) :=
    .lam hn (.scalar (hp.weaken.ofDigits (hp.weaken.ℓ.array (hs.rows hn hp.ℓ.quick).entry.entry.quick)))
  .dite (.ltNat hi hn) ((labels.comp Fast.self.subtypeVal).app hi.restrict.finMk).quick hp.zero.restrict

end Known

theorem local_readTargets : Local Size.readTargets := by
  refine ⟨fun {_ _ p _} hp hs => hp.targetsBelow ?_⟩
  have hp' : Known fun z : Σ z : Σ a, Fin (depth (p a).ℓ), Fin (leaves (p z.1).ℓ) => p z.1.1 := hp.weaken.weaken
  have width := (hp'.width (h := fun z => z.1.2.val) (by fast) fun z => z.1.2.2.le).quick
  exact hp'.readLabel (hp'.k.quick.subNat (.const 1)) hs.weaken.weaken
    ((quick_var.finVal.mulNat (width.mulNat (.const 2))).addNat (width.subNat (.const 1)))

/-! ## Printing the solutions -/

/-- A stage that prints a given number of rows of an array. -/
theorem Finishes.print_rows {w m n : Size → ℕ} (hm : Quick m) (hn : Few n) (short : About m Size.total) :
    Finishes (w := w) (fun _ => 0) fun p _ (z : ℕ × (Fin (m p) → Str (n p))) => ((List.ofFn z.2).take z.1).flatMap bits := by
  refine ⟨fun {Γ _ p _ z} I hz => ?_⟩
  let rows (a : Γ) (i : Fin (min (z a).1 (m (p a)))) := (z a).2 (i.castLE (Nat.min_le_right ..))
  have count := hz.fst.quick.minNat (quick_comp hm I.known.quick)
  have width := (hn.comp I.known.quick).quick
  have hrows : Accessible rows := .lam count (hz.snd.weaken.app Fast.var.finVal.finMk)
  have le (a) := Nat.mul_le_mul_right (n (p a)) (Nat.min_le_right (z a).1 (m (p a)))
  have output := fast_ofFn (f := fun a i => (rows a i.divNat i.modNat).val) (count.mulNat width)
    (hrows.flatten count width).entry.quick.zmodVal
  obtain ⟨M, time, about, outputs⟩ := I.exists_machine (n := fun p => m p * n p) (output.mono le) (short.mul_few hn)
    fun a => List.length_ofFn.trans_le (le a)
  refine ⟨[M], time, about, fun a _ => ?_⟩
  obtain ⟨_, outputs, time⟩ := outputs a
  rw [show (List.ofFn (z a).2).take (z a).1 = .ofFn (rows a) from List.ext_getElem (by simp) (by simp [rows]), flatMap_bits]
  exact .last outputs time

/-! ## The solver -/

/-- It reads the table, runs Wagner's algorithm and prints the result. -/
theorem finishes_solutions {w : Size → ℕ} {name : ∀ p : Size, p.Position → Str (w p)} (hname : Local name) (hw : Few w) :
    Finishes Size.limit fun p H (s : Targets p.setup.Label (depth p.ℓ)) =>
      (p.solutions (H ∘ name p) s).1.flatMap fun z => bits (p.writeLabels z) := by
  have table := (Batched.query (X := Size.Position)).table.on (γ := fun p => Targets p.setup.Label (depth p.ℓ))
    (fun _ _ q => q) ⟨fun hp _ => hp.table hp.k.quick .position⟩
  have listed := table.bind (batched_solutions.on (fun _ (s, F) => (none, F, s, 0))
    ⟨fun hp hz => .pair .none (hz.snd.pair (hz.fst.pair hp.zeros))⟩)
  have print := (Finishes.print_rows (w := w) Known.self.limit (Known.self.k.mul Known.self.ℓ)
    (about_limit.trans (.of_le Size.le_total))).comp
    (fun p (z : Targets p.setup.Label (depth p.ℓ) × (Fin 1 → ℕ × (Fin p.limit → p.Tuple))) =>
      ((z.2 0).1, p.writeLabels ∘ (z.2 0).2))
    ⟨fun hp hz =>
      have result := hz.snd.app (.const 0)
      result.fst.pair (.lam hp.limit (hp.weaken.writeLabels hp.weaken.k.quick result.snd.entry))⟩
  refine (listed.run (N := fun _ => 1) (fun p z => name p z.2) (fun _ s _ => s) hw (.const 1)
    (.of_le fun p => (one_mul _).trans_le p.le_total) ⟨fun hp hz => hname.run hp hz.snd⟩
    ⟨fun _ hs => .lam (.const 1) hs.weaken⟩ print).mono (by simp) fun p H s => ?_
  dsimp only [Size.Task.solutions]
  rw [← List.map_ofFn, ← List.map_take, take_copy _ (Size.solutions ..).2, List.flatMap_map]
  rfl

end Time

/-- **Sorting lists all solutions.** -/
theorem sorting_lists_all : SortingListsAll := by
  have hp := Known.self
  obtain ⟨-, query, name, -⟩ := (Writable.fin hp.k.quick fun _ => Nat.two_pow_pos _).prod .label
  let _ := Stored.comap Size.single
  have length := (hp.k.of_le (hp.k.quick.subNat (.const 1)) fun _ => Nat.sub_le ..).mul hp.ℓ
  have I := determines_single.input.append length.quick (.of_few length Size.total_pos)
  obtain ⟨solver, time, about, computes⟩ :=
    (finishes_solutions name (((Few.log2 hp.k.quick).add (.const 1)).add hp.ℓ)).run I
      (local_readTargets.run I.known (.ofArray (quick_comp length.quick I.known.quick) quick_var))
  obtain ⟨C, total⟩ := about.exists_exponent
  refine ⟨solver, C, fun ℓ large => ?_⟩
  let p := Size.single ⟨ℓ, large⟩
  refine ⟨p.setup, p.ofDigits.symm.toEquiv, _, query p, fun H s short => ?_⟩
  obtain ⟨string, input, rfl⟩ := p.exists_string s
  obtain ⟨nodup, all⟩ := p.solutions_spec _ _ short
  have run := computes ⟨⟨ℓ, large⟩, string⟩ H
  simp only [Size.bits_writeLabels] at run
  rw [input] at run
  exact ⟨_, nodup, all, run.mono le_rfl (by simpa only [Size.total, p, one_mul, Nat.log2_two_pow] using total p)⟩

end QuantumMerkle
