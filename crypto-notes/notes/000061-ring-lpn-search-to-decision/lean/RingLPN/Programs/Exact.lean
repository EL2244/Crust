import RingLPN.Programs.Play
import Shared.Complexity.PolyTime.Calculus.MoreLists
import Shared.Cryptography.Efficient

/-!
# Sampling in polynomial time with an oracle

`OSample e μ O` says that, given the code `e a` of the parameters, an oracle program draws exactly from `μ a` with the
oracle `O a`. The oracle may depend on a part of `a` that the code does not show, so one program serves for all oracles.
The rules here extend the library's `PSample`, and the tactic `ptime` applies them by following the shape of an
experiment.
-/

noncomputable section
namespace RingLPN
open Complexity Cryptography

/-- The bit that a program receives: a fair coin, or an answer of the oracle. -/
def answer {Q : Type} (O : Q → Law F2) (q : Option Q) : Law F2 := q.elim (unif F2) O

theorem OracleProgram.run_eq_play {X Q Y : Type} (W : OracleProgram X Q Y) (D : Q → Law F2) (x : X) :
    W.run D x = (play (fun h => answer D (W.next x h)) W.steps).map (W.output x) := by
  have same (k : ℕ) : W.history D x k = play (fun h => answer D (W.next x h)) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [history, ih]; rfl
  rw [run, same]

/-- A play of fair coins is a uniform string. -/
theorem play_coins (r : ℕ) : play (fun _ => unif F2) r = law (List.ofFn : Str r → List F2) := by
  rw [play_independent (fun _ => unif F2) fun _ _ => rfl, law, unif_fun]

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {Q X Y ι : α → Type} [∀ a, Coded (Q a)] [∀ a, Coded (X a)]
  [∀ a, Coded (Y a)] [∀ a, Coded (ι a)] {O : ∀ a, Q a → Law F2}

/-- Given the code `e a` and the oracle `O a`, one can draw exactly from `μ a` in polynomial time. -/
def OSample (e : α → Tree) {Q Y : α → Type} [∀ a, Coded (Q a)] [∀ a, Coded (Y a)] (μ : ∀ a, Law (Y a))
    (O : ∀ a, Q a → Law F2) : Prop :=
  ∃ (r : α → ℕ) (next : ∀ a, List F2 → Option (Q a)) (out : ∀ a, List F2 → Y a), PTime e r ∧
    PTime (ext e fun _ => List F2) (fun p => next p.1 p.2) ∧ PTime (ext e fun _ => List F2) (fun p => out p.1 p.2) ∧
    ∀ a, μ a = (play (fun h => answer (O a) (next a h)) (r a)).map (out a)

variable {μ : ∀ a, Law (X a)} {ν ν' : ∀ a, Law (Y a)} {k r : α → ℕ}

theorem _root_.Cryptography.PSample.oSample (h : PSample e ν) : OSample e ν O := by
  obtain ⟨r, g, hr, hg, eq⟩ := h
  refine ⟨r, fun _ _ => none, fun a h => g a fun i => h.getD i.val 0, hr, by ptime, by ptime, fun a => ?_⟩
  simp [eq, answer, play_coins]

@[ptime] theorem ptime_interpret {out : ∀ a, List F2 → X a → F2} {l : ∀ a, List (X a)}
    (hout : PTime (ext (ext e fun _ => List F2) fun p => X p.1) fun p => out p.1.1 p.1.2 p.2) (hl : PTime e l) :
    PTime e fun a => interpret (out a) (l a) :=
  PTime.foldl_of_invariant (l := l) (f := fun a h x => h ++ [out a h x]) (fun _ i (h : List F2) => h.length ≤ i)
    ((SmallIf.length_le (n := fun a => (l a).length) (by ptime) (by ptime)).mono fun _ _ ⟨_, hi, h⟩ => h.trans hi)
    (fun _ => le_rfl) (fun _ _ _ _ _ h => by simpa using h) (by ptime) (by ptime) (by ptime)

namespace OSample

theorem congr (h : OSample e ν O) (eq : ∀ a, ν' a = ν a) : OSample e ν' O := (funext eq : ν' = ν) ▸ h

theorem pull (h : OSample e ν O) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    OSample e' (fun a => ν (φ a)) fun a => O (φ a) :=
  let ⟨r, next, out, hr, hnext, hout, eq⟩ := h
  ⟨fun a => r (φ a), fun a => next (φ a), fun a => out (φ a), hr.pull φ hφ, hnext.pull _ (hφ.ext_map fun _ => List F2),
    hout.pull _ (hφ.ext_map fun _ => List F2), fun a => eq (φ a)⟩

/-- One call to the oracle. -/
theorem ask {q : ∀ a, Q a} (hq : PTime e q) : OSample e (fun a => O a (q a)) O :=
  ⟨fun _ => 1, fun a _ => some (q a), fun _ h => h.getD 0 0, by ptime, by ptime, by ptime, fun a => by simp [play, answer]⟩

/-- A program that has no question to ask only tosses coins. -/
theorem pSample {O : α → Empty → Law F2} (h : OSample e ν O) : PSample e ν := by
  obtain ⟨r, next, out, hr, -, hout, eq⟩ := h
  refine (PSample.law (e := e) (f := fun a (ρ : Str (r a)) => out a (List.ofFn ρ)) (by ptime) (by ptime)).congr fun a => ?_
  have coins (q : Option Empty) : answer (O a) q = unif F2 := by rcases q with _ | ⟨⟨⟩⟩; rfl
  simp only [eq, coins, play_coins, law_map]

@[ptime] protected theorem pure {y : ∀ a, Y a} (h : PTime e y) : OSample e (fun a => Law.pure (y a)) O :=
  (PSample.pure h).oSample

@[ptime] theorem map {f : ∀ a, X a → Y a} (h : OSample e μ O) (hf : PTime (ext e X) fun p => f p.1 p.2) :
    OSample e (fun a => (μ a).map (f a)) O :=
  let ⟨r, next, out, hr, hnext, hout, eq⟩ := h
  ⟨r, next, fun a h => f a (out a h), hr, hnext, hf.substAlong _ ptree_ext hout, fun a => congrArg (·.map (f a)) (eq a)⟩

/-- Over short inputs `x`, the number of steps need not depend on the input. -/
theorem common {f : ∀ a, X a → Law (Y a)} {short : ∀ a, X a → Prop}
    (h : OSample (ext e X) (fun p => f p.1 p.2) fun p => O p.1) (small : SmallIf e short) :
    ∃ (r : α → ℕ) (next : ∀ a, X a → List F2 → Option (Q a)) (out : ∀ a, X a → List F2 → Y a), PTime e r ∧
      PTime (ext (ext e X) fun _ => List F2) (fun p => next p.1.1 p.1.2 p.2) ∧
      PTime (ext (ext e X) fun _ => List F2) (fun p => out p.1.1 p.1.2 p.2) ∧
      ∀ a x, short a x → f a x = (play (fun h => answer (O a) (next a x h)) (r a)).map (out a x) := by
  obtain ⟨r, next, out, hr, hnext, hout, eq⟩ := h
  obtain ⟨size, hsize, le_size⟩ := small
  obtain ⟨b, hb, le_b⟩ := PBound.uniform (m := fun a x => r ⟨a, x⟩) hr.pbound hsize
  obtain ⟨most, hmost, le_most⟩ := hb.exists_ptime
  have cut : PTime (ext (ext e X) fun _ => List F2) fun p => out p.1 (p.2.take (r p.1)) := by ptime
  refine ⟨most, fun a x => next ⟨a, x⟩, fun a x h => out ⟨a, x⟩ (h.take (r ⟨a, x⟩)), hmost, hnext,
    cut, fun a x hx => (eq ⟨a, x⟩).trans ?_⟩
  rw [← play_take _ ((le_b a x (le_size a x hx)).trans (le_most a))]
  rfl

@[ptime] protected theorem bind {f : ∀ a, X a → Law (Y a)} (h : OSample e μ O)
    (hf : OSample (ext e X) (fun p => f p.1 p.2) fun p => O p.1) : OSample e (fun a => (μ a).bind (f a)) O := by
  obtain ⟨r, next, out, hr, hnext, hout, eq⟩ := h
  obtain ⟨r', next', out', hr', hnext', hout', eq'⟩ := common (O := O) (f := fun a h => f a (out a h))
    (hf.pull (fun p : Σ _ : α, List F2 => ⟨p.1, out p.1 p.2⟩) (ptree_ext.node hout))
    (SmallIf.length_le (e := e) (n := r) (by ptime) (by ptime))
  refine ⟨fun a => r a + r' a, fun a h => if h.length < r a then next a h else next' a (h.take (r a)) (h.drop (r a)),
    fun a h => out' a (h.take (r a)) (h.drop (r a)), by ptime, by ptime, by ptime, fun a => ?_⟩
  simp only [eq, Law.map_bind, apply_ite (answer (O a))]
  exact (Law.bind_congr_support _ fun h mem => eq' a h (length_of_mem_play mem).le).trans (play_append ..)

@[ptime] theorem prod (h : OSample e μ O) (h' : OSample e ν O) : OSample e (fun a => (μ a).prod (ν a)) O := by
  unfold Law.prod; ptime

@[ptime] protected theorem ite {c : α → Prop} [∀ a, Decidable (c a)] (hc : PDec e c) (h : OSample e ν O)
    (h' : OSample e ν' O) : OSample e (fun a => if c a then ν a else ν' a) O := by
  refine ((h.prod h').map (f := fun a p => if c a then p.1 else p.2) (by ptime)).congr fun a => ?_
  split_ifs
  exacts [(Law.prod_map_fst _ _).symm, (Law.prod_map_snd _ _).symm]

/-! ## Loops -/

/-- `k` programs of `r` steps each are run in turn, and the bits that each receives are recorded. -/
theorem rounds {next : ∀ a, List (List F2) → List F2 → Option (Q a)} (hr : PTime e r) (hk : PTime e k)
    (hnext : PTime (ext (ext e fun _ => List (List F2)) fun _ => List F2) fun p => next p.1.1 p.1.2 p.2) :
    OSample e (fun a => play (fun l => play (fun h => answer (O a) (next a l h)) (r a)) (k a)) O :=
  ⟨fun a => k a * r a, fun a h => next a (blocks (r a) (h.length / r a) h) (h.drop (h.length / r a * r a)),
    fun a => blocks (r a) (k a), by ptime, by unfold blocks; ptime, by unfold blocks; ptime, fun _ => play_blocks ..⟩

theorem piFin {f : ∀ a, Fin (k a) → Law (Y a)} (hk : PTime e k)
    (h : OSample (ext e fun a => Fin (k a)) (fun p => f p.1 p.2) fun p => O p.1) : OSample e (fun a => Law.pi (f a)) O := by
  obtain ⟨b, hb, le⟩ := (Listed.fin hk).bounded
  obtain ⟨r, next, out, hr, hnext, hout, eq⟩ := h.common (short := fun _ _ => True) ⟨b, hb, fun a i _ => le a i⟩
  refine ((rounds (next := fun a l h => if lt : l.length < k a then next a ⟨l.length, lt⟩ h else none) hr hk
    (by ptime)).map (f := fun a l i => out a i (l.getD i.val [])) (by ptime)).congr fun a => ?_
  rw [play_independent (fun i => play (fun h => answer (O a) (next a i h)) (r a)) fun l lt => by simp only [dite_eq_left lt],
    funext fun i => eq a i trivial, Law.pi_map]
  simp

/-- Independent runs, one for each of polynomially many indices. -/
@[ptime] theorem pi [∀ a, Finite (ι a)] {f : ∀ a, ι a → Law (Y a)} (hι : Listed e ι)
    (h : OSample (ext e ι) (fun p => f p.1 p.2) fun p => O p.1) : OSample e (fun a => Law.pi (f a)) O := by
  have (a : α) := Fintype.ofFinite (ι a)
  obtain ⟨φ, hφ, hψ⟩ := hι.exists_equivFin
  have numbered := piFin (O := O) (f := fun a j => f a ((φ a).symm j)) (e := e) (by ptime)
    (h.pull (fun p : Σ a, Fin (Fintype.card (ι a)) => ⟨p.1, (φ p.1).symm p.2⟩) (ptree_ext.node hψ.unlam))
  refine (numbered.map (f := fun a y i => y (φ a i))
    (.lam (by ptime) (.app (fun q : Σ p : Σ a, Fin (Fintype.card (ι a)) → Y a, ι p.1 => q.1.2) _ PTime.var.weaken
      hφ.weaken.unlam))).congr fun a => ?_
  rw [Law.pi_map_comp _ (φ a).injective]
  simp

/-- Runs one after the other, each of which yields a bit that the later ones may use. -/
protected theorem play {step : α → List F2 → Law F2} (hk : PTime e k)
    (h : OSample (ext e fun _ => List F2) (fun p => step p.1 p.2) fun p => O p.1) :
    OSample e (fun a => play (step a) (k a)) O := by
  obtain ⟨r, next, out, hr, hnext, hout, eq⟩ :=
    common (O := O) (f := step) h (SmallIf.length_le (n := k) (by ptime) (by ptime))
  exact ((rounds (next := fun a l => next a (interpret (out a) l)) hr hk (by ptime)).map
    (f := fun a => interpret (out a)) (by ptime)).congr fun a => (play_congr fun h lt => eq a h lt.le).trans (play_map ..)

/-- An oracle that can be run can take the place of the given one. -/
protected theorem answer {D : ∀ a, X a → Law F2} (h : OSample (ext e X) (fun p => D p.1 p.2) fun p => O p.1) :
    OSample (ext e fun a => Option (X a)) (fun p => answer (D p.1) p.2) fun p => O p.1 := by
  obtain ⟨r, next, out, hr, hnext, hout, eq⟩ := h
  refine ⟨fun p => p.2.elim 1 fun x => r ⟨p.1, x⟩, fun p h => p.2.elim none fun x => next ⟨p.1, x⟩ h,
    fun p h => p.2.elim (h.getD 0 0) fun x => out ⟨p.1, x⟩ h, by ptime, by ptime, by ptime, ?_⟩
  rintro ⟨a, _ | x⟩
  exacts [by simp [play, answer], eq ⟨a, x⟩]

end OSample
end RingLPN
