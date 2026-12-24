import Sylvanite.Spec.Oracle
/-! The standard games over the oracle programs of note 000005. `Games/VCVio` proves them equal to the experiments of VCVio. -/
open Sylvanite ENNReal
namespace Games
variable {Q M PK SK S α β : Type} {R : Q → Type}

/-- A signature scheme whose algorithms may ask the oracle `R`. -/
structure Scheme (Q : Type) (R : Q → Type) (M PK SK S : Type) where
  keygen : Comp Q R (PK × SK)
  sign : PK → SK → M → Comp Q R S
  verify : PK → M → S → Comp Q R Bool

/-- A forger asks the oracle (left) and the signer (right). -/
abbrev Forger (Q : Type) (R : Q → Type) (M PK S : Type) := PK → Comp (Q ⊕ M) (SumR R fun _ => S) (M × S)

/-- Passes queries on, signs messages and lists them with their signatures, newest first. -/
def Scheme.signer (X : Scheme Q R M PK SK S) (pk : PK) (sk : SK) :
    ∀ q : Q ⊕ M, List (M × S) → Comp Q R (SumR R (fun _ => S) q × List (M × S))
  | .inl q, l => .query q fun r => .pure (r, l)
  | .inr m, l => (X.sign pk sk m).bind fun s => .pure (s, (m, s) :: l)

/-- The forger wins if its output verifies and is `fresh` for the list of signed messages. -/
def Scheme.forge (X : Scheme Q R M PK SK S) (fresh : List (M × S) → M × S → Bool) (A : Forger Q R M PK S) : Comp Q R Bool :=
  X.keygen.bind fun k => ((A k.1).sim (X.signer k.1 k.2) []).bind fun o =>
    (X.verify k.1 o.1.1 o.1.2).bind fun v => .pure (fresh o.2 o.1 && v)

open Classical in
/-- Existential unforgeability under chosen messages. -/
noncomputable def Scheme.euf (X : Scheme Q R M PK SK S) := X.forge fun l o => decide (o.1 ∉ l.map Prod.fst)

open Classical in
/-- Strong unforgeability under chosen messages. -/
noncomputable def Scheme.suf (X : Scheme Q R M PK SK S) := X.forge fun l o => decide (o ∉ l)

/-- Forgery from the key alone. -/
def Scheme.nma (X : Scheme Q R M PK SK S) (A : PK → Comp Q R (M × S)) : Comp Q R Bool :=
  X.keygen.bind fun k => (A k.1).bind fun o => X.verify k.1 o.1 o.2

/-- The law of the output when the oracle is a random function with answers from `D`. -/
noncomputable def rom [DecidableEq Q] (D : ∀ q, PMF (R q)) (c : Comp Q R α) : PMF α := (c.run (ro D) []).map Prod.fst

/-- The weight that counts oracle queries, and the one that counts signing queries. -/
def hashes : Q ⊕ M → ℕ := Sum.elim (fun _ => 1) fun _ => 0
def signs : Q ⊕ M → ℕ := Sum.elim (fun _ => 0) fun _ => 1

/-- No oracle tells the two programs apart. -/
def Same (c c' : Comp Q R α) : Prop := ∀ (σ : Type) (h : ∀ q, σ → PMF (R q × σ)) (s : σ), c.run h s = c'.run h s

theorem run_bind {σ} (h : ∀ q, σ → PMF (R q × σ)) (c : Comp Q R α) (f : α → Comp Q R β) (s : σ) :
    (c.bind f).run h s = (c.run h s).bind fun o => (f o.1).run h o.2 := by
  induction c generalizing s <;> simp_all [Comp.bind, Comp.run]

theorem run_sim {Q' R' σ τ} (g : ∀ q, τ → Comp Q' R' (R q × τ)) (h : ∀ q, σ → PMF (R' q × σ)) (c : Comp Q R α) (t : τ) (s : σ) :
    (c.sim g t).run h s =
      (c.run (fun q (u : τ × σ) => ((g q u.1).run h u.2).map fun o => (o.1.1, o.1.2, o.2)) (t, s)).map fun o => ((o.1, o.2.1), o.2.2) := by
  induction c generalizing t s <;> simp_all [Comp.sim, Comp.run, run_bind, PMF.pure_map, PMF.map_bind, PMF.bind_map, Function.comp_def]

theorem Same.refl (c : Comp Q R α) : Same c c := fun _ _ _ => rfl
theorem Same.symm {c c' : Comp Q R α} (h : Same c c') : Same c' c := fun _ _ _ => (h ..).symm
theorem Same.trans {c c' c'' : Comp Q R α} (h : Same c c') (h' : Same c' c'') : Same c c'' := fun _ _ _ => (h ..).trans (h' ..)

theorem Same.bind {c c' : Comp Q R α} {f f' : α → Comp Q R β} (h : Same c c') (hf : ∀ a, Same (f a) (f' a)) :
    Same (c.bind f) (c'.bind f') := fun σ o s => by
  rw [run_bind, run_bind, h]; exact congrArg _ (funext fun _ => hf ..)

theorem Same.sim {Q' R' τ} {c c' : Comp Q R α} {g g' : ∀ q, τ → Comp Q' R' (R q × τ)} (h : Same c c')
    (hg : ∀ q t, Same (g q t) (g' q t)) (t : τ) : Same (c.sim g t) (c'.sim g' t) := fun σ o s => by
  rw [run_sim, run_sim, h]; congr; funext q u; rw [hg]

theorem Same.rom [DecidableEq Q] {c c' : Comp Q R α} (h : Same c c') (D : ∀ q, PMF (R q)) : rom D c = rom D c' :=
  congrArg (PMF.map Prod.fst) (h ..)

/-- Two schemes whose algorithms no oracle tells apart. -/
structure Scheme.Same (X Y : Scheme Q R M PK SK S) : Prop where
  keygen : Games.Same X.keygen Y.keygen
  sign : ∀ pk sk m, Games.Same (X.sign pk sk m) (Y.sign pk sk m)
  verify : ∀ pk m s, Games.Same (X.verify pk m s) (Y.verify pk m s)

theorem Scheme.Same.forge {X Y : Scheme Q R M PK SK S} (h : X.Same Y) (fresh) {A B : Forger Q R M PK S}
    (hA : ∀ pk, Games.Same (A pk) (B pk)) : Games.Same (X.forge fresh A) (Y.forge fresh B) :=
  h.keygen.bind fun k => ((hA _).sim (fun q l => by
    rcases q with q | m
    · exact .refl _
    · exact (h.sign _ _ _).bind fun _ => .refl _) _).bind fun _ => (h.verify _ _ _).bind fun _ => .refl _

theorem Scheme.Same.nma {X Y : Scheme Q R M PK SK S} (h : X.Same Y) {A B : PK → Comp Q R (M × S)}
    (hA : ∀ pk, Games.Same (A pk) (B pk)) : Games.Same (X.nma A) (Y.nma B) :=
  h.keygen.bind fun _ => (hA _).bind fun _ => h.verify _ _ _

end Games
