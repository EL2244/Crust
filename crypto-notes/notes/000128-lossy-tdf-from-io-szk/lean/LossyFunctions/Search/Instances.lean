import LossyFunctions.Statements
import LossyFunctions.Search.Planting
import LossyFunctions.Cycle.Compile
import LossyFunctions.Cycle.WorstCase

/-!
# A collision-resistant key is a hard instance

The easy direction of Theorem 11.1. Each of the three obfuscated programs, written out as a circuit, satisfies the
promise of its search problem. So a circuit that solved all instances would find a collision of every key.
-/

noncomputable section
namespace LossyFunctions.Search
open Complexity Cryptography Filter Function Shared

variable {O : PerfectObfuscator} {P : PermutableFamily} {S : Sizes} {a b : ℕ → ℕ} {program : Program a b}

theorem isProj_fit {n : ℕ} (m : ℕ) : IsProj (fit m : Str n → Str m) := isProj_resize

/-- A search problem is hard if keys can be turned into instances whose solutions contain collisions. -/
theorem noCircuitSolves_of_resistsCollisions {α : Type} [Coded α] {right : ∀ s, α → Str s × Str s → Prop}
    {C : Compiled S program} (resists : ResistsCollisions O C) (problem : ∀ n, Str (O.length (S.size n)) → α)
    (efficient : Efficient problem) (read : ∀ n s, Str s × Str s → Str (a n) × Str (a n))
    (wires : ∀ n s, IsProj (read n s))
    (sound : ∀ᶠ n in atTop, ∀ key ∈ (O.publish C n).support, ∀ s y, right s (problem n key) y →
      Collides (O.run (S.size n) (a n) (b n) key) (read n s y)) : NoCircuitSolves right := by
  have length := (O.samplable_publish C).length
  obtain ⟨s, hs, short⟩ := (by ptime [efficient.call] : PSample enc fun n => law (problem n)).exists_codeLength_le
  replace short (n key) := short n _ (mem_support_law.2 ⟨key, rfl⟩)
  obtain ⟨t, ht, write⟩ : PolySize fun n key => input (s n) (problem n key) :=
    Efficient.polySize (by efficient [efficient.call])
  let Solves (s size : ℕ) :=
    ∃ m, ∃ D : Str s → Str m × Str m, HasCirc D size ∧ ∀ x, codeLength x ≤ s → right m x (D (input s x))
  suffices hard : ∀ c, ∀ᶠ s in atTop, ¬ Solves s (s ^ c) from fun c => (hard c).mono fun _ hard D hD =>
    by_contra fun none => hard ⟨_, D, hD, fun x short => by_contra fun wrong => none ⟨x, short, wrong⟩⟩
  refine hard_of_sizes (fun {s s' _ _} ⟨m, D, hD, solves⟩ le le' => ?_) (polyBounded_of_pbound hs.pbound) fun c => ?_
  · exact ⟨m, fun z => D (fit s' z), (hD.comp_proj (isProj_fit s')).mono le',
      fun x short => by simpa only [fit_input short] using solves x (short.trans le)⟩
  obtain ⟨d, total⟩ := polyBounded_iff_eventually.1
    ((polyBounded_iff_eventually.2 ⟨c, .of_forall fun n => le_refl (n ^ c)⟩).add ht)
  filter_upwards [resists (d + 1), sound, total, eventually_ge_atTop 2]
    with n resists sound total two ⟨m, D, hD, solves⟩
  have rarely := resists.mono (total.trans (Nat.pow_le_pow_right (by omega) d.le_succ))
    (one_div_natCast_le Nat.two_pos (two.trans (Nat.le_self_pow d.succ_ne_zero n))) _
    ((wires n m).comp_circ (hD.comp (write n)))
  have always := (O.publish C n).pr_mono_support (E := fun _ => True)
    fun key mem _ => sound key mem m _ (solves _ (short n key))
  rw [Law.pr_eq_one _ fun _ => trivial] at always
  exact absurd (always.trans rarely) (by norm_num)

/-- A program can be written out as a circuit, with its input prepared in any efficient way. -/
theorem exists_netlist_run {l : ℕ → ℕ} (O : PerfectObfuscator) (S : Sizes) (hl : PTime enc l) (ha : PTime enc a)
    (hb : PTime enc b) (prepare : ∀ n, Str (l n) → Str (a n)) (efficient : Efficient prepare) :
    ∃ N : ∀ n, Str (O.length (S.size n)) → Netlist (Fin (l n)) (Fin (b n)), Efficient N ∧
      ∀ n key, (N n key).run = fun x => O.run (S.size n) (a n) (b n) key (prepare n x) := by
  have hsize := S.size_polyTime.ptime
  obtain ⟨N, hN, runs⟩ := PTime.exists_netlist (e := ext enc fun n => Str (O.length (S.size n)))
    (f := fun p x => O.run (S.size p.1) (a p.1) (b p.1) p.2 (prepare p.1 x))
    (by unfold PerfectObfuscator.run; ptime [O.efficient.eval.call₂, efficient.call])
  exact ⟨fun n key => N ⟨n, key⟩, efficient_iff.2 hN, fun n key => runs ⟨n, key⟩⟩

theorem collisionsHard_of_resistsCollisions {C : Compiled S program} (resists : ResistsCollisions O C)
    (ha : PTime enc a) (hb : PTime enc b) (fits : ∀ n, a n ≤ S.size n ∧ b n ≤ S.size n) {promise : AnyCircuit → Prop}
    (shape : ∀ᶠ n in atTop, ∀ K N, Netlist.run N = program n (S.k n) K → promise ⟨a n, b n, N⟩) :
    CollisionsHard promise := by
  obtain ⟨N, hN, runs⟩ := exists_netlist_run O S ha ha hb (fun _ x => x) (by efficient)
  refine noCircuitSolves_of_resistsCollisions resists (fun n key => (⟨a n, b n, N n key⟩ : AnyCircuit))
    (efficient_iff.2 (PTree.node ha.weaken (PTree.node hb.weaken (efficient_iff.1 hN))))
    (fun n _ y => (fit (a n) y.1, fit (a n) y.2))
    (fun n _ => ((isProj_fit (a n)).comp (.fst .id)).prodMk ((isProj_fit (a n)).comp (.snd .id)))
    (shape.mono fun n shape key mem s y solves => ?_)
  obtain ⟨K, same⟩ := O.run_publish C (fits n).1 (fits n).2 mem
  simpa only [AnyCircuit.run, runs, Collides] using solves (shape K _ ((runs n key).trans same))

/-- A lossy key is regular and not one-to-one. -/
theorem regularCollisionsHard_of_keeping {r : ℕ → ℕ} {C : Compiled S (keeping P r)} (fits : ∀ n, 2 * n + 1 ≤ S.size n)
    (allowed : MayKeep r) (resists : ResistsCollisions O C) : RegularCollisionsHard := by
  obtain ⟨-, _, -, bounds⟩ := allowed
  refine collisionsHard_of_resistsCollisions resists (by ptime) (by ptime) (fun n => by have := fits n; omega)
    (bounds.mono fun n ⟨_, loses⟩ K N runs => ⟨2 ^ (n - r n), Nat.le_self_pow (by omega) 2, ?_⟩)
  rw [AnyCircuit.run, runs]
  exact ((regular_truncation (m := 2 * n) loses.le (by omega)).comp_perm (P.perm _ n K.1)).congr
    fun _ _ => (Equiv.injective _).eq_iff.symm

/-- A permutation with its last bit deleted is two-to-one. -/
theorem collisionsHard_of_droppingLastBit {C : Compiled S (droppingLastBit P)} (fits : ∀ n, 2 * n + 1 ≤ S.size n)
    (resists : ResistsCollisions O C) : CollisionsHard fun f => Regular 2 f.run ∧ f.1 = f.2.1 + 1 := by
  refine collisionsHard_of_resistsCollisions resists (by ptime) (by ptime) (fun n => by have := fits n; omega)
    ((eventually_ge_atTop 1).mono fun n pos K N runs => ⟨?_, (Nat.sub_add_cancel pos).symm⟩)
  have := (regular_fit (Nat.sub_le n 1)).comp_perm (P.perm _ n K.1)
  rw [Nat.sub_sub_self pos] at this
  rwa [AnyCircuit.run, runs]

/-- Fixing the first input bit of the program gives two circuits that compute permutations. -/
theorem clawsHard_of_pairOfPermutations {C : Compiled S (pairOfPermutations P)} (fits : ∀ n, 2 * n + 1 ≤ S.size n)
    (resists : ResistsCollisions O C) : ClawsHard := by
  choose N hN runs using fun c : F2 => exists_netlist_run (l := fun n => n) (a := fun n => n + 1) (b := fun n => n) O S
    (by ptime) (by ptime) (by ptime) (fun _ x => Fin.cons c x) (by efficient)
  have hn : PTime (ext enc fun n => Str (O.length (S.size n))) fun p => p.1 := PTree.self.fst
  refine noCircuitSolves_of_resistsCollisions resists (fun n key => (⟨n, N 0 n key, N 1 n key⟩ : TwoCircuits))
    (efficient_iff.2 (PTree.node hn (PTree.node (efficient_iff.1 (hN 0)) (efficient_iff.1 (hN 1)))))
    (fun n _ y => (Fin.cons 0 (fit n y.1), Fin.cons 1 (fit n y.2)))
    (fun n _ => .prodMk (.cons (.const _) ((isProj_fit n).comp (.fst .id)))
      (.cons (.const _) ((isProj_fit n).comp (.snd .id))))
    (.of_forall fun n key mem s y solves => ?_)
  obtain ⟨K, same⟩ := O.run_publish C (n := n) (by have := fits n; omega) (by have := fits n; omega) mem
  have bijective (c) : Bijective (N c n key).run := by
    rw [runs, same]
    exact (P.perm (S.k n) n (if c = 0 then K.1 else K.2)).bijective
  exact ⟨fun e => by simpa using congrFun e 0, by simpa only [runs] using solves (bijective 0) (bijective 1)⟩

end LossyFunctions.Search
