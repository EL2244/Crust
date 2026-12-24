import Games.Rational.Prog
/-! The forgery game over finite rational coins is the game of `Games/Layer.lean`. -/
open Sylvanite ENNReal
namespace Games.Rational
variable {X Y M PK SK S : Type}

/-- The scheme with dice. Where a coin stops an algorithm, it returns `k₀`, `s₀` or `false`. -/
noncomputable def Scheme.layer (F : Scheme X Y M PK SK S) (k₀ : PK × SK) (s₀ : S) : Games.Scheme X (fun _ => Y) M PK SK S where
  keygen := dice (toDice (fun _ => id) k₀ F.keygen)
  sign pk sk m := dice (toDice (fun _ => id) s₀ (F.sign pk sk m))
  verify pk m s := dice (toDice (fun _ => id) false (F.verify pk m s))

theorem forge_plays {x} (F : Scheme X Y M PK SK S) (hF : x → F.Total) (k₀ s₀ new) {A : Forger X Y M PK S} {B}
    (h : ∀ pk, Plays x tag (A pk) (B pk)) : Plays x (fun _ => id) (F.forge new A) ((F.layer k₀ s₀).forge new B) :=
  (toDice_plays _ _ _ fun y => (hF y).keygen).bind fun k => ((h _).via (fun l q => by
    rcases q with q | m
    · exact (Plays.ask q).bind fun y => .ret (Sum.inl y, l)
    · refine fun σ τ φ st o H s f => ?_
      have := (toDice_plays (fun _ => id) s₀ _ fun y => (hF y).sign k.1 k.2 m).bind (fun s => .ret (Sum.inr (α := Y) s, (m, s) :: l)) σ τ φ st o H s f
      simp only [Games.Scheme.signer, run_bind, Ex_bind, Comp.run, Ex_pure] at this ⊢
      exact this) _).bind fun o =>
    (toDice_plays _ _ _ fun y => (hF y).verify _ _ _).bind fun _ => .ret _

variable [DecidableEq X] (F : Scheme X Y M PK SK S) (k₀ : PK × SK) (s₀ : S) (new) (u : List Y) (hu : u ≠ [])

/-- Every forger with dice wins the standard game as often as its form in the note wins the note's game. -/
theorem forge_ofDice (hF : F.Total) (B : PK → Dice (X ⊕ M) (SumR (fun _ => Y) fun _ => S) (M × S)) :
    ENNReal.ofReal (chance u (F.forge new fun pk => ofDice untag (B pk)) : ℚ) =
      rom (fun _ => entry u hu) ((F.layer k₀ s₀).forge new fun pk => dice (B pk)) true :=
  ((forge_plays F (fun _ => hF) k₀ s₀ new fun _ => ofDice_plays _ _ (by rintro (_ | _) _ <;> rfl) _).chance u hu).eq trivial

/-- Every forger of the note wins at most as often as its form with dice wins the standard game. -/
theorem forge_toDice (o₀ : M × S) (A : Forger X Y M PK S) :
    ENNReal.ofReal (chance u (F.forge new A) : ℚ) ≤
      rom (fun _ => entry u hu) ((F.layer k₀ s₀).forge new fun pk => dice (toDice tag o₀ (A pk))) true :=
  ((forge_plays (x := False) F nofun k₀ s₀ new fun _ => toDice_plays _ _ _ nofun).chance u hu).1

/-- The same for forgery from the key alone. -/
theorem nma_ofDice (hF : F.Total) (B : PK → Dice X (fun _ => Y) (M × S)) :
    ENNReal.ofReal (chance u (F.nma fun pk => ofDice (fun _ => some) (B pk)) : ℚ) =
      rom (fun _ => entry u hu) ((F.layer k₀ s₀).nma fun pk => dice (B pk)) true :=
  (Plays.chance (x := True) ((toDice_plays _ _ _ fun _ => hF.keygen).bind fun _ => (ofDice_plays _ _ (fun _ _ => rfl) _).bind fun _ =>
    toDice_plays _ _ _ fun _ => hF.verify _ _ _) u hu).eq trivial

theorem nma_toDice (o₀ : M × S) (A : PK → Prog X Y (M × S)) :
    ENNReal.ofReal (chance u (F.nma A) : ℚ) ≤
      rom (fun _ => entry u hu) ((F.layer k₀ s₀).nma fun pk => dice (toDice (fun _ => id) o₀ (A pk))) true :=
  (Plays.chance (x := False) ((toDice_plays _ _ _ nofun).bind fun _ => (toDice_plays _ _ _ nofun).bind fun _ =>
    toDice_plays _ _ _ nofun) u hu).1

omit [DecidableEq X] in
theorem euf_eq (G : Games.Scheme X (fun _ => Y) M PK SK S) : G.euf = G.forge (fresh false) := rfl
omit [DecidableEq X] in
theorem suf_eq (G : Games.Scheme X (fun _ => Y) M PK SK S) : G.suf = G.forge (fresh true) := rfl

/-- With a list of all answers: the EUF-CMA game, or the strong game, with a uniform random oracle. -/
theorem forge_uniform [Fintype Y] [Nonempty Y] (hn : u.Nodup) (ha : ∀ y, y ∈ u) (hF : F.Total) (strong : Bool)
    (B : PK → Dice (X ⊕ M) (SumR (fun _ => Y) fun _ => S) (M × S)) :
    ENNReal.ofReal (chance u (F.forge (fresh strong) fun pk => ofDice untag (B pk)) : ℚ) =
      rom (Sylvanite.unif fun _ => Y) ((if strong then (F.layer k₀ s₀).suf else (F.layer k₀ s₀).euf) fun pk => dice (B pk)) true := by
  have hu := List.ne_nil_of_mem (ha (Classical.arbitrary Y))
  rw [forge_ofDice F k₀ s₀ _ u hu hF, entry_eq u hu hn ha]
  cases strong <;> rfl

end Games.Rational
