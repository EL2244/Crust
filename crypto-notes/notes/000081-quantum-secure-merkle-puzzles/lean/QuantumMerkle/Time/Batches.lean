import QuantumMerkle.Time.Stages

/-!
# Procedures that ask their queries in batches

Independent calls of a procedure, such as Alice's `k m` calls of `Make`, run side by side and share their batches. So the
number of stages stays constant. To make this automatic, the cost of a procedure is defined for any number of such calls.
-/

noncomputable section
namespace QuantumMerkle.Time
open Complexity Complexity.WordRAM Cryptography
variable {X X' α β γ : Size → Type} [∀ p, Probe (X p)] [∀ p, Probe (X' p)] [∀ p, Probe (α p)] [∀ p, Probe (β p)]
  [∀ p, Probe (γ p)] {n Q Q' T T' : Size → ℕ}

/-- The procedure `f` costs `Q` queries and time about `T`: a party that has the time for `N` calls can make them with `N Q`
queries, and then go on. Call number `i` has the argument `arg v i`, and asks its query `x` as the string `name (i, x)`. -/
structure Batched (Q T : Size → ℕ) (f : ∀ p, (X p → Entry p.ℓ) → α p → β p) : Prop where
  run : ∀ {w N R : Size → ℕ} {V : Size → Type} [∀ p, Probe (V p)] (name : ∀ p, Fin (N p) × X p → Str (w p))
    (arg : ∀ p, V p → Fin (N p) → α p) {out : ∀ p, (Str (w p) → Entry p.ℓ) → V p × (Fin (N p) → β p) → List ℕ},
    Few w → Quick N → About (fun p => N p * T p) Size.total → Local name → Local arg → Finishes R out →
      Finishes (fun p => N p * Q p + R p) fun p H v => out p H (v, fun i => f p (fun x => H (name p (i, x))) (arg p v i))

namespace Batched
variable {f f' : ∀ p, (X p → Entry p.ℓ) → α p → β p}

theorem mono (h : Batched Q T f) (le : ∀ p, Q p ≤ Q' p) (about : About T T')
    (eq : ∀ p H x, f' p H x = f p H x := by intros; rfl) : Batched Q' T' f' :=
  ⟨fun name arg _ hw hN time hname harg rest => (h.run name arg hw hN ((about.mul_left _).trans time) hname harg rest).mono
    (fun p => Nat.add_le_add_right (Nat.mul_le_mul_left _ (le p)) _) (by simp only [eq, implies_true])⟩

theorem slower (h : Batched Q T f) (about : About T T') : Batched Q T' f := h.mono (fun _ => le_rfl) about

theorem pure (g : ∀ p, α p → β p) (hg : Local g) : Batched (X := X) (fun _ => 0) T fun p _ => g p :=
  ⟨fun _ arg _ _ hN _ _ harg rest => (rest.comp (fun p v => (v, fun i => g p (arg p v i)))
    ⟨fun hp hv => hv.pair (hg.map hp (quick_comp hN hp.quick) (harg.run hp hv))⟩).mono (by simp)⟩

/-- The argument is prepared by a local function. -/
theorem on (h : Batched Q T f) (g : ∀ p, γ p → α p) (hg : Local g) : Batched Q T fun p H x => f p H (g p x) :=
  ⟨fun name arg _ hw hN time hname harg rest => h.run name (fun p v i => g p (arg p v i)) hw hN time hname
    ⟨fun hp hv => hg.map hp (quick_comp hN hp.quick) (harg.run hp hv)⟩ rest⟩

theorem query : Batched (X := X) (fun _ => 1) (fun _ => 1) fun _ H x => H x :=
  ⟨fun name arg _ hw hN time hname harg rest => (rest.ask (fun p v i => name p (i, arg p v i))
    ⟨fun hp hv => .lam (quick_comp hN hp.quick) (hname.run hp.weaken (.pair (.scalar .var) (harg.run hp hv).entry))⟩ hw hN
    (time.mono (by simp))).mono (by simp)⟩

/-- A computation without queries, whose result `d` stays in memory and is looked at through `view`. -/
theorem compute {δ : Size → Type} [∀ p, Stored (δ p)] (d : ∀ p, α p → δ p) (view : ∀ p, δ p → β p) (pos : ∀ p, 0 < T p)
    (fast : ∀ {Γ : Type} [Stored Γ] {p : Γ → Size} {x : ∀ a, α (p a)}, Known p → Accessible x →
      Fast (fun a => T (p a)) fun a => d (p a) (x a))
    (hview : Accessible fun z : Σ p, δ p => view z.1 z.2) :
    Batched (X := X) (fun _ => 0) T fun p _ x => view p (d p x) := by
  refine ⟨fun {_ N _ _ _} _ arg _ _ hN time _ harg rest => ?_⟩
  refine (rest.compute (fun p v i => d p (arg p v i)) (fun p ds i => view p (ds i))
    (fun {_ _ p _} hp hv => ?_) ?_).mono (by simp)
  · refine .lam_sum (fun a _ => T (p a)) (fast_of_quick (quick_comp hN hp.quick)) (fast hp.weaken (harg.run hp hv).entry)
      (((time.add time).within hp).mono fun a => ?_)
    simpa [Nat.mul_add] using Nat.le_mul_of_pos_right _ (pos _)
  · exact .lam (quick_comp hN Fast.self.sigmaFst)
      (hview.comp (φ := fun z : Σ z : Σ p, Fin (N p) → δ p, Fin (N z.1) => ⟨z.1.1, z.1.2 z.2⟩) (by fast))

/-- One procedure after another. The second also sees the argument of the first. -/
theorem bind {g : ∀ p, (X p → Entry p.ℓ) → α p × β p → γ p} (h : Batched Q T f) (h' : Batched Q' T g) :
    Batched (fun p => Q p + Q' p) T fun p H x => g p H (x, f p H x) := by
  refine ⟨fun {_ N _ V _} name arg _ hw hN time hname harg rest => ?_⟩
  have second := h'.run name (fun p (z : V p × (Fin (N p) → β p)) i => (arg p z.1 i, z.2 i)) hw hN time hname
    ⟨fun hp hz => .lam (quick_comp hN hp.quick) ((harg.run hp hz.fst).entry.pair hz.snd.entry)⟩
    (rest.comp (fun _ z => (z.1.1, z.2)) ⟨fun _ hz => hz.fst.fst.pair hz.snd⟩)
  exact (h.run name arg hw hN time hname harg second).mono fun _ => le_of_eq (by ring)

/-- The result is put together by a local function. -/
theorem finish (h : Batched Q T f) (g : ∀ p, α p × β p → γ p) (hg : Local g) :
    Batched Q T fun p H x => g p (x, f p H x) := h.bind (pure g hg)

theorem pair {g : ∀ p, (X p → Entry p.ℓ) → α p → γ p} (h : Batched Q T f) (h' : Batched Q' T g) :
    Batched (fun p => Q p + Q' p) T fun p H x => (f p H x, g p H x) :=
  h.bind ((h'.on (fun p (z : α p × β p) => z.1) ⟨fun _ hz => hz.fst⟩).finish (fun _ z => (z.1.2, z.2))
    ⟨fun _ hz => hz.fst.snd.pair hz.snd⟩)

/-- Calls side by side, each on its own part of the oracle. -/
theorem parallel (h : Batched Q T f) (hn : Quick n) (part : ∀ p, Fin (n p) × X p → X' p) (hpart : Local part) :
    Batched (fun p => n p * Q p) (fun p => n p * T p)
      fun p H (x : Fin (n p) → α p) j => f p (fun q => H (part p (j, q))) (x j) := by
  refine ⟨fun {_ N _ V _} name arg _ hw hN time hname harg rest => ?_⟩
  refine (h.run (N := fun p => N p * n p) (fun p z => name p (z.1.divNat, part p (z.1.modNat, z.2)))
    (fun p v i => arg p v i.divNat i.modNat) hw (hN.mulNat hn) (time.mono fun _ => (mul_assoc ..).le) ⟨fun hp hz => ?_⟩
    ⟨fun hp hv => ?_⟩ (rest.comp (fun _ z => (z.1, fun i j => z.2 (Fin.mkDivMod i j))) ⟨fun hp hz => ?_⟩)).mono
    (by simp [mul_assoc]) (by simp)
  all_goals replace hN := quick_comp hN hp.quick; replace hn := quick_comp hn hp.quick
  · exact hname.run hp (.pair (.scalar (hz.fst.quick.finVal.divNat hn).finMk)
      (hpart.run hp (.pair (.scalar (hz.fst.quick.finVal.modNat hn).finMk) hz.snd)))
  · exact .flatten hN hn (harg.run hp hv)
  · exact hz.fst.pair (.rows hN hn hz.snd)

/-- Calls side by side. -/
theorem array (h : Batched Q T f) (hn : Quick n) :
    Batched (fun p => n p * Q p) (fun p => n p * T p) fun p H (x : Fin (n p) → α p) j => f p H (x j) :=
  h.parallel hn (fun _ z => z.2) ⟨fun _ hz => hz.snd⟩

/-- A single call, whose result is printed. -/
theorem finishes {w : Size → ℕ} {name : ∀ p, X p → Str (w p)} {write : ∀ p, β p → Str (n p)} (h : Batched Q T f)
    (time : About T Size.total) (hname : Local name) (hw : Few w) (hwrite : Local write) (hn : Quick n)
    (short : About n Size.total) : Finishes Q fun p H x => bits (write p (f p (fun q => H (name p q)) x)) :=
  (h.run (N := fun _ => 1) (fun p z => name p z.2) (fun _ x _ => x) hw (.const 1) (time.mono (by simp))
    ⟨fun hp hz => hname.run hp hz.snd⟩ ⟨fun _ hx => .lam (.const 1) hx.weaken⟩
    ((Finishes.print hn short).comp (fun p z => write p (z.2 0)) ⟨fun hp hz => hwrite.run hp (hz.snd.app (.const 0))⟩)).mono
    (by simp)

end Batched
end QuantumMerkle.Time
