import Games.Layer.Coins
/-! The games of the layer have content: `suf` and `euf` can be won and lost, and the two differ. -/
open Sylvanite ENNReal
namespace Games
variable {Q M PK SK S σ : Type} {R : Q → Type}

theorem forge_mono (X : Scheme Q R M PK SK S) {f f' : List (M × S) → M × S → Bool} (le : ∀ l o, f l o → f' l o) (A : Forger Q R M PK S)
    (h : ∀ q, σ → PMF (R q × σ)) (s : σ) :
    ((X.forge f A).run h s).map Prod.fst true ≤ ((X.forge f' A).run h s).map Prod.fst true := by
  simp only [true_eq_Ex, Scheme.forge, run_bind, Ex_map, Ex_bind, Comp.run, Ex_pure]
  refine ENNReal.tsum_le_tsum fun k => mul_le_mul_right (ENNReal.tsum_le_tsum fun o => mul_le_mul_right
    (ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _) _) _
  have := le o.1.2 o.1.1
  cases v.1 <;> cases e : f o.1.2 o.1.1 <;> simp_all

/-- A forgery on a new message is a strong forgery. -/
theorem euf_le_suf [DecidableEq Q] (D : ∀ q, PMF (R q)) (X : Scheme Q R M PK SK S) (A : Forger Q R M PK S) :
    rom D (X.euf A) true ≤ rom D (X.suf A) true :=
  forge_mono X (fun _ o h => by simp only [decide_eq_true_eq] at h ⊢; exact fun m => h (List.mem_map_of_mem m)) A _ _

/-- A forger that asks for no signature. -/
def silent (A : PK → Comp Q R (M × S)) : Forger Q R M PK S := fun pk => (A pk).subst fun q => Comp.ask (R := SumR R fun _ => S) (.inl q)

/-- Forgery from the key alone is forgery by a forger that asks for no signature. -/
theorem euf_silent (X : Scheme Q R M PK SK S) (A : PK → Comp Q R (M × S)) : Same (X.euf (silent A)) (X.nma A) := by
  have e (pk sk) (c : Comp Q R (M × S)) :
      (c.subst fun q => Comp.ask (R := SumR R fun _ => S) (.inl q)).sim (X.signer pk sk) [] = c.bind fun o => .pure (o, []) := by
    induction c <;> simp_all [Comp.subst, Comp.sim, Comp.ask, Comp.bind, Scheme.signer]
  intro σ h s
  simp [Scheme.euf, Scheme.forge, Scheme.nma, silent, e, run_bind, Comp.run]

/-- Asks for a signature on `m` and returns `f` of it. -/
def replay (m : M) (f : S → S) : Forger Q R M PK S := fun _ => .query (.inr m) fun s => .pure (m, f s)

/-- A signature that was asked for does not win `suf`, and so, by `euf_le_suf`, not `euf`. -/
theorem replay_loses [DecidableEq Q] (D : ∀ q, PMF (R q)) (X : Scheme Q R M PK SK S) (m : M) : rom D (X.suf (replay m id)) true = 0 := by
  simp [rom, Scheme.suf, Scheme.forge, replay, Comp.sim, Scheme.signer, run_bind, Comp.run]

/-- A scheme that signs with `false` and accepts everything. -/
def lax : Scheme Q R M Unit Unit Bool := ⟨.pure ((), ()), fun _ _ _ => .pure false, fun _ _ _ => .pure true⟩

/-- A changed signature on a signed message wins `suf` and not `euf`, and any other message wins `euf`. -/
theorem lax_separates [DecidableEq Q] (D : ∀ q, PMF (R q)) (m : M) :
    rom D (lax.suf (replay m not)) true = 1 ∧ rom D (lax.euf (replay m not)) true = 0 ∧
      rom D (lax.euf fun _ => .pure (m, false)) true = 1 := by
  simp [rom, lax, Scheme.suf, Scheme.euf, Scheme.forge, replay, Comp.sim, Scheme.signer, Comp.bind, Comp.run, PMF.pure_map]

end Games
