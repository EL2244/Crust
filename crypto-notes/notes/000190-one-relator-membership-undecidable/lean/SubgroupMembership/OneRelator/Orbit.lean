import SubgroupMembership.OneRelator.Bennett
import Shared.Complexity.Computability.Minsky
import Shared.Complexity.Computability.Partrec

/-!
# One orbit lists an enumerable set (Proposition 5.3)

For a computable sequence `0 = x 0, x 1, x 2, …` without repetitions, a round trip from a main line takes `2 ^ x i` to
`2 ^ x (i + 1)`.

In the paper the backward orbit of the base point searches for ever. Here it is empty: the main line has type `(2, 1)`,
and its in-port for the odd numbers is left free.
-/

namespace SubgroupMembership

open Complexity Function Gadget Relation

/-- The orbit of the point 1 of the line `L` begins there, and meets `L` exactly in the set `S`. -/
structure Network.Lists (net : Network) (L : net.Line) (S : Set ℤ) : Prop where
  outs_eq : net.outs L = 1
  begins : ∀ x, ¬net.Step x (L, 1)
  reaches_iff : ∀ N, net.Reaches (L, 1) (L, N) ↔ N ∈ S

namespace Gadget

/-- **Lemma 5.4** for a partial computable function, where it is defined. -/
theorem exists_eval_partrec {f : ℕ →. ℕ} (hf : Partrec f) {p q : Counter} (ne : p ≠ q) :
    ∃ g : Gadget Unit Unit, ∀ x, ∀ y ∈ f x, g.Takes () (p ^ x) () (p ^ x * q ^ y) := by
  classical
  have graph : REPred fun z : ℕ × ℕ => (f z.1).toOption = some z.2 := by
    have test : Computable fun w : (ℕ × ℕ) × ℕ => if w.2 = w.1.2 then some () else none :=
      (Primrec.ite (Primrec.eq.comp .snd (Primrec.snd.comp .fst)) (.const _) (.const _)).to_comp
    refine (((hf.comp Computable.fst).bind test.ofOption.to₂).dom_re).of_eq fun z => ?_
    simp [Part.dom_iff_mem, Part.toOption_eq_some_iff]
  obtain ⟨P, hP⟩ := IsEnumerable.exists_whileProgram (f := fun x => (f x).toOption)
    (rePred_iff_isEnumerable.1 graph)
  exact (exists_eval P ne).imp fun g h x y hy => h x y ((hP _ _).2 ⟨y, Part.toOption_eq_some_iff.2 hy, rfl⟩)

def two : Counter := ⟨2, Nat.prime_two⟩

def three : Counter := ⟨3, Nat.prime_three⟩

/-- One round computes the next term, and erases the last one by running its computation from the next one backwards. -/
theorem exists_round {x : ℕ → ℕ} (hx : Computable x) (inj : Injective x) :
    ∃ g : Gadget Unit Unit, ∀ i, g.Takes () (2 ^ x i) () (2 ^ x (i + 1)) := by
  replace hx := hx.turingComputable
  have shifted : TuringComputable fun i => x (i + 1) := by computable
  obtain ⟨next, hnext⟩ := hx.exists_whileProgram_of_injective shifted inj
  obtain ⟨previous, hprevious⟩ := shifted.exists_whileProgram_of_injective hx (inj.comp Nat.succ_injective)
  have ne : two ≠ three := by decide
  obtain ⟨compute, computes⟩ := exists_eval next ne
  obtain ⟨erase, erases⟩ := exists_eval previous ne.symm
  refine ⟨compute ≫ erase.reverse ≫ move three two, fun i => ?_⟩
  have first : compute.Takes () (2 ^ x i) () (2 ^ x i * 3 ^ x (i + 1)) := computes _ _ (hnext i)
  have second : erase.reverse.Takes () (2 ^ x i * 3 ^ x (i + 1)) () (3 ^ x (i + 1)) :=
    (erases _ _ (hprevious i)).reverse.congr (mul_comm ..) rfl
  have third : (move three two).Takes () (3 ^ x (i + 1)) () (2 ^ x (i + 1)) :=
    (move_takes (w := 1) ne.symm (by simp) (by simp) _).congr (mul_one _) (mul_one _)
  exact first.andThen (second.andThen third)

/-! ## Closing the cycle -/

variable (g : Gadget Unit Unit)

/-- A point or a port of the gadget, once the main line `none` has been added. -/
abbrev inner (x : g.Point) : Option g.Line × ℤ := (some x.1, x.2)

theorem inner_injective : Injective g.inner := fun _ _ h => by simpa [Prod.ext_iff] using h

/-- The gadget and the main line, wired in a cycle. -/
def close : Network where
  Line := Option g.Line
  ins l := l.elim 2 g.ins
  outs l := l.elim 1 g.outs
  type | none => .inr ⟨rfl, Nat.two_pos⟩ | some l => g.type l
  Wire x y := (∃ u v, g.Wire u v ∧ x = g.inner u ∧ y = g.inner v) ∨
    x = (none, 0) ∧ y = g.inner (g.entry ()) ∨ x = g.inner (g.exit ()) ∧ y = (none, 0)
  unique := by
    have outside (u) : g.inner u ≠ (none, 0) := by simp
    rintro _ _ _ _ (⟨u, v, w, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨u', v', w', rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp only [g.inner_injective.eq_iff, outside, (outside _).symm, iff_false, false_iff]
    exacts [g.unique w w', fun e => g.entry_free _ _ (e ▸ w), fun e => g.exit_free _ _ (e ▸ w),
      fun e => g.entry_free _ _ (e ▸ w'), fun e => g.exit_free _ _ (e ▸ w')]

variable {g}

theorem step_inner {x y : g.Point} (h : g.Step x y) : g.close.Step (g.inner x) (g.inner y) :=
  ⟨.inl ⟨_, _, h.1, rfl, rfl⟩, h.2⟩

/-- A round trip leaves the main line, stays inside the gadget, and comes back with the value doubled. -/
theorem Takes.round_trip {k k' : ℕ} (h : g.Takes () k () k') :
    ∃ x y, g.close.Step (none, k) (g.inner x) ∧ g.Reaches x y ∧ g.close.Step (g.inner y) (none, (2 * k' : ℕ)) := by
  obtain ⟨x, y, hx, hy, inside⟩ := Network.Passes.reaches h
  obtain ⟨⟨entry, input⟩, exit, output⟩ := And.intro (Prod.mk.inj hx) (Prod.mk.inj hy)
  refine ⟨x, y, ⟨.inr (.inl ⟨?_, congrArg g.inner entry⟩), Eq.trans ?_ input.symm⟩, inside,
    .inr (.inr ⟨congrArg g.inner exit, ?_⟩), output.trans ?_⟩
  all_goals simp [Network.inValue, Network.outValue, close]

/-- If the round trips lead from each `v i` to the next, the orbit meets the main line in these points and no others. -/
theorem close_lists {v : ℕ → ℕ} (first : v 0 = 1) (round : ∀ i, ∃ k, g.Takes () (v i) () k ∧ v (i + 1) = 2 * k) :
    g.close.Lists none (Set.range fun i => (v i : ℤ)) := by
  have trip (i) : ∃ x y, g.close.Step (none, v i) (g.inner x) ∧ g.Reaches x y ∧ g.close.Step (g.inner y) (none, v (i + 1)) :=
    let ⟨_, takes, eq⟩ := round i
    eq ▸ takes.round_trip
  choose x y enter inside leave using trip
  -- since θ is a function, the orbit consists of these trips
  have only {z} (h : g.close.Reaches (none, 1) z) : ∃ i, z = (none, (v i : ℤ)) ∨ ∃ u, g.Reaches u (y i) ∧ z = g.inner u := by
    induction h with
    | refl => exact ⟨0, .inl (by rw [first]; rfl)⟩
    | tail _ step ih =>
      obtain ⟨i, rfl | ⟨u, rest, rfl⟩⟩ := ih
      · exact ⟨i, .inr ⟨_, inside i, (step.unique (enter i)).1 rfl⟩⟩
      obtain rfl | ⟨u', next, rest⟩ := rest.cases_head
      · exact ⟨i + 1, .inl ((step.unique (leave i)).1 rfl)⟩
      · exact ⟨i, .inr ⟨u', rest, (step.unique (step_inner next)).1 rfl⟩⟩
  refine ⟨rfl, fun z step => ?_, fun N => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨_, _, _, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ := step.1 <;> cases e
  · obtain ⟨i, e | ⟨_, _, e⟩⟩ := only h <;> cases e
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    induction i with
    | zero => simp only [first]; exact .refl
    | succ i ih =>
      have through := ReflTransGen.lift (p := g.close.Step) g.inner (fun _ _ => step_inner) _ _ (inside i)
      exact ((ih.tail (enter i)).trans through).tail (leave i)

end Gadget

/-- **Proposition 5.3.** Some network lists the numbers `2 ^ x i`. -/
theorem Network.exists_lists {x : ℕ → ℕ} (hx : Computable x) (inj : Injective x) (first : x 0 = 0) :
    ∃ (net : Network) (L : net.Line), net.Lists L (Set.range fun i => ((2 ^ x i : ℕ) : ℤ)) := by
  obtain ⟨round, takes⟩ := exists_round hx inj
  refine ⟨(round ≫ (inc two).reverse).close, none, close_lists (by rw [first]; rfl) fun i => ?_⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (first ▸ inj.ne i.succ_ne_zero)
  have even : 2 ^ x (i + 1) = 2 * 2 ^ n := by rw [hn, pow_succ']
  exact ⟨2 ^ n, (even ▸ takes i).andThen (inc_takes two _).reverse, even⟩

end SubgroupMembership
