import RamSpace.Background.Numbering

/-!
# Recursive procedures and the size of their stack

A procedure works on global registers of the type `G` and may call one recursive routine, whose argument has the type `C`. Its
local variables are those of Lean, and a run is charged for them while they are in scope. So the cost of a run is the size of
its stack: the arguments and local variables of all calls that have begun and not yet returned. The registers are not charged,
but a copy of them would be. `Background.Recursion` proves that this cost, with the registers, is all the space that is needed.
-/

namespace RamSpace

inductive Proc (G C : Type) : Type → Type 1
  /-- Return a value, which may depend on the registers. -/
  | read {β : Type} (f : G → β) : Proc G C β
  /-- Change the registers in place. -/
  | update (f : G → G) : Proc G C Unit
  | call (c : C) : Proc G C Unit
  /-- Run `p`, and keep its result while `k` runs. -/
  | bind {β γ : Type} [Numbered β] (p : Proc G C β) (k : β → Proc G C γ) : Proc G C γ
  /-- A loop of `n` rounds, which keeps its counter and one value. -/
  | fold {β : Type} [Numbered β] (n : ℕ) (start : β) (step : Fin n → β → Proc G C β) : Proc G C β

@[inherit_doc Proc.bind] scoped macro:10 "let! " x:ident " ← " p:term:11 "; " k:term:10 : term => `(Proc.bind $p fun $x => $k)

/-- One procedure after another. -/
scoped macro:10 p:term:11 " ;; " q:term:10 : term => `(Proc.bind $p fun _ : Unit => $q)

namespace Proc

variable {G C β γ : Type}

abbrev ret (b : β) : Proc G C β := read fun _ => b

/-- A loop over the elements of a finite type. -/
noncomputable def forEach {ι : Type} [Numbered ι] [Counted ι] (p : ι → Proc G C Unit) : Proc G C Unit :=
  fold (count ι) () fun i _ => p (nth i)

variable [Numbered C]

/-- `Runs body p g b g' s`: started with `g` in the registers, `p` returns `b` and leaves `g'` there, and its stack never has more
than `s` bits. A call with the argument `c` runs `body c`. -/
inductive Runs (body : C → Proc G C Unit) : {β : Type} → Proc G C β → G → β → G → ℕ → Prop
  | read {β : Type} {f : G → β} {g s} : Runs body (read f) g (f g) g s
  | update {f g s} : Runs body (update f) g () (f g) s
  | call {c g g' s s'} : Runs body (body c) g () g' s' → size c + s' < s → Runs body (call c) g () g' s
  | bind {β γ : Type} [Numbered β] {p} {k : β → Proc G C γ} {g g' g'' b r s s'} : Runs body p g b g' s →
      Runs body (k b) g' r g'' s' → size b + s' ≤ s → Runs body (bind p k) g r g'' s
  | fold {β : Type} [Numbered β] {n step s s'} (b : ℕ → β) (g : ℕ → G) :
      (∀ i : Fin n, Runs body (step i (b i)) (g i) (b (i + 1)) (g (i + 1)) s') →
      (∀ i ≤ n, size n + size (b i) + s' ≤ s) → Runs body (fold n (b 0) step) (g 0) (b n) (g n) s

variable {body : C → Proc G C Unit} {g g' g'' : G} {s s' : ℕ}

theorem Runs.mono {p : Proc G C β} {b : β} (h : Runs body p g b g' s) (le : s ≤ s') : Runs body p g b g' s' := by
  induction h generalizing s' with
  | read => exact .read
  | update => exact .update
  | call h lt => exact .call h (lt.trans_le le)
  | bind _ h fits ih => exact .bind (ih le) h (fits.trans le)
  | fold b g h fits => exact .fold b g h fun i hi => (fits i hi).trans le

theorem Runs.cast {p : Proc G C β} {b : β} {h h' : G} (run : Runs body p g b g' s) (start : g = h) (stop : g' = h') :
    Runs body p h b h' s := start ▸ stop ▸ run

/-- A result of at most `n` bits is kept. -/
theorem Runs.keep [Numbered β] {p : Proc G C β} {k : β → Proc G C γ} {b : β} {r : γ} {n : ℕ} (hp : Runs body p g b g' s)
    (bits : size b ≤ n) (hk : Runs body (k b) g' r g'' s) : Runs body (p.bind k) g r g'' (s + n) :=
  (hp.mono (Nat.le_add_right ..)).bind hk (by omega)

theorem Runs.seq {p : Proc G C Unit} {q : Proc G C β} {b : β} (hp : Runs body p g () g' s) (hq : Runs body q g' b g'' s) :
    Runs body (p ;; q) g b g'' s := hp.bind hq (Nat.zero_add s).le

end Proc

end RamSpace
