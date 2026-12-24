import Common.Hops.Proof.LawPlay
import Common.Seeded
import Games.N000001.Signature
import Games.Layer.Lattice
import Games.Layer.Keyed
import Games.Layer.Kem
/-! The assumptions of note 000001 are the standard games. A solver may call the oracles of its world; the game sees the law of its output. -/
open Sylvanite Common Classical
namespace Games.N000001
variable {Q α β : Type} {R : Q → Type}

theorem law_sample (E : Env Q R) (p : PMF β) (k : β → Comp Q R α) : law E (.sample p k) = p.bind fun b => law E (k b) := by
  simp only [law, Comp.run, PMF.map_bind]; exact PMF.bind_comm ..

theorem law_draw (E : Env Q R) {c : Comp Q R β} {p : PMF β} (h : Same c (.sample p .pure)) (k : β → Comp Q R α) :
    law E (c.bind k) = p.bind fun b => law E (k b) := by
  rw [← law_sample]; unfold law; congr; funext s; exact congrArg _ ((h.bind fun _ => .refl _) _ _ _)

/-- `tell`, the form of `Common.prg` and `Common.circular`, is the distance of two bits. The note keeps the sign. -/
theorem tell_eq (E : Env Q R) (real ideal : Prog Q R β) (D) :
    |Common.tell E real ideal D| = (adv (law E (bit (up (real >>= D)))) (law E (bit (up (ideal >>= D))))).toReal := by
  rw [adv_toReal, Common.tell, pr_eq, pr_eq]

/-- The generic LWE problem, for a public value that is drawn without the oracles, is noisy learning with the error inside `f`. -/
theorem lwe_eq {A S T : Type} [Fintype T] [Nonempty T] [AddZeroClass T] (E : Env Q R) {pub : Prog Q R A} {μ : PMF A}
    (h : Same (up pub) (.sample μ .pure)) (f : A → S → T) (χ : PMF S) (D) : let D' := fun x : A × T => law E (bit (up (D x.1 x.2)))
    |lwe E pub f χ D| = (adv (lweReal μ χ (PMF.pure 0) (fun s a => f a s) D') (lweIdeal μ (unif _) D')).toReal := by
  intro D'
  rw [adv_toReal]
  simp only [lwe, pr_eq, up_bind, up_sample, bit, bind_assoc, Comp.bind, law_draw E h, law_sample, lweReal, lweIdeal, D', PMF.pure_bind, add_zero]

/-- The worlds with an independent matrix or a fixed ExpandA draw it without the oracles. -/
theorem matrix_same {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (H e) :
    Same (up World.rom.matrix) (.sample (unif _) .pure) ∧ Same (up (World.romWith ν).matrix) (.sample (unif _) .pure) ∧
      Same (up (World.plain H e).matrix) (.sample ((unif Rho).map fun rho => (rho, e rho)) .pure) :=
  ⟨.refl _, .refl _, fun _ _ _ => by simp only [Comp.run, PMF.bind_map]; rfl⟩

/-- The chance in a game of `Common/Hops` is that of its code under the lazy random oracle. -/
theorem chance_eq {I : Type} (Γ : Game I R α) (A) : Γ.chance A = (rom Γ.ν (up (Γ.play A)) true).toReal := by
  rw [Hop.chance_eq]; exact congrArg (fun p : PMF Bool => (p true).toReal) (lazy_eq Γ.ν _ [])

section
variable (W : World) (μ : PMF (Rho × Mat)) (hμ : Same (up W.matrix) (.sample μ .pure))
include hμ

/-- MLWE for independent `s₁` and `s₂` of any laws is noisy learning with `s₁` as the secret and `s₂` as the error. -/
theorem mlwe_any (p₁ : PMF (Vec 5 ℤ)) (p₂ : PMF (Vec 6 ℤ)) (D : W.Distinguisher (Vec 6 Fq)) : let D' := fun x : (Rho × Mat) × Vec 6 Fq => law W.env (bit (up (D x.1 x.2)))
    |W.mlwe (p₁.bind fun s => p₂.map (s, ·)) D| =
      (adv (lweReal μ p₁ (p₂.map modq) (fun s a => a.2.app (modq s)) D') (lweIdeal μ (unif _) D')).toReal := by
  intro D'
  rw [World.mlwe, lwe_eq W.env hμ]
  simp only [lweReal, D', image, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, add_zero]

/-- MLWE under ML-DSA-65 is noisy learning with `s₁` as the secret and `s₂` as the error. The note keeps the sign. -/
theorem mlwe_eq (D : W.Distinguisher (Vec 6 Fq)) : let D' := fun x : (Rho × Mat) × Vec 6 Fq => law W.env (bit (up (D x.1 x.2)))
    |W.mlwe65 D| = (adv (lweReal μ (boxInt 5 (-4) 8) ((boxInt 6 (-4) 8).map modq) (fun s a => a.2.app (modq s)) D')
      (lweIdeal μ (unif _) D')).toReal := by
  exact mlwe_any W μ hμ _ _ D

/-- MSIS is the search for a short nonzero vector in the kernel of `[A | I]`. -/
theorem msis_eq (b₁ b₂ : ℕ) (B) : W.msis b₁ b₂ B =
    (sis μ (fun a (y : Vec 5 Fq × Vec 6 Fq) => decide (y ≠ 0 ∧ a.2.app y.1 + y.2 = 0 ∧ size (centred y.1) ≤ b₁ ∧ size (centred y.2) ≤ b₂))
      (fun a => law W.env (up (B a))) true).toReal := by
  simp only [World.msis, World.Pr, pr_eq, up_bind, up_pure, bit, bind_assoc, Comp.bind, law_draw W.env hμ, sis, law_bind_pure]
  exact congrArg (fun f : _ → _ → Bool => ((μ.bind fun a => (law W.env (up (B a))).map (f a)) true).toReal)
    (funext₂ fun a y => decide_eq_decide.2 Iff.rfl)
end

/-- A response `(u, z, c)` is short, gives the hashed vector, and `c` is the oracle's value. -/
noncomputable def fits (ζ : ℕ) (A : Mat) (t : Vec 6 Fq) (h : Bytes × Vec 6 Fq) (y : Fin 256 → ℤ) (r : Vec 6 Fq × Vec 5 Fq × (Fin 256 → ℤ)) : Bool :=
  decide (h.2 = r.1 + A.app r.2.1 + scale r.2.2 t ∧ size (centred r.1) ≤ ζ ∧ size (centred r.2.1) ≤ ζ ∧ size r.2.2 ≤ ζ ∧ y = r.2.2)

/-- A solver of the note, which also names the input of the oracle. -/
def named (B : Mat → Vec 6 Fq → Prog (Bytes × Vec 6 Fq) (fun _ => Fin 256 → ℤ) (Bytes × Vec 6 Fq × Vec 5 Fq × (Fin 256 → ℤ)))
    (a : Mat × Vec 6 Fq) : Comp (Bytes × Vec 6 Fq) (fun _ => Fin 256 → ℤ) ((Bytes × Vec 6 Fq) × Vec 6 Fq × Vec 5 Fq × (Fin 256 → ℤ)) :=
  (up (B a.1 a.2)).bind fun o => .pure ((o.1, o.2.1 + a.1.app o.2.2.1 + scale o.2.2.2 a.2), o.2)

/-- SelfTargetMSIS with one oracle is the standard game in which the challenger asks the oracle (`selfTarget_ask` gives VCVio's form). -/
theorem stmsis_eq (κ ζ B) : stmsisOne κ ζ B = (selfTarget' (unif _) κ (fits ζ) (named B) true).toReal := by
  simp only [stmsisOne, pr_eq, up_bind, up_sample, up_pure, up_call, bit, bind_assoc, Comp.bind, law_sample, selfTarget', unif_prod, named, fits,
    true_and, law_random]
  congr!

/-- A standard solver does no better than the note's solver that drops the hashed vector. -/
theorem stmsis_back (κ ζ B) : (selfTarget (unif _) κ (fits ζ) B true).toReal ≤
    stmsisOne κ ζ fun A t => down ((B (A, t)).bind fun o => .pure (o.1.1, o.2)) := by
  rw [stmsis_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((selfTarget_le ..).trans ?_)
  simp only [selfTarget', named, up_down, bind_assoc, Comp.bind, rom, run_bind, PMF.map_bind]
  refine bind_le fun a => bind_le fun o => ?_
  by_cases h : o.1.1.2 = o.1.2.1 + a.1.app o.1.2.2.1 + scale o.1.2.2.2 a.2
  · rw [← h]
  · simp [Comp.run, fits, h, PMF.map_bind, PMF.pure_map]

/-- Collisions of a fixed function. -/
theorem collision_eq {X Y : Type} (E : Env Q R) (f : X → Y) (B) :
    Common.collision E (fun x => pure (f x)) B = (Games.collision f (law E (up B)) true).toReal := by
  simp only [Common.collision, pr_eq, up_bind, up_pure, bit, bind_assoc, Comp.bind, law_bind_pure, Games.collision]
  congr!

section
variable {K X Y : Type} (E : Env Q R)

/-- Answers calls of the environment by its law, and passes the others on. -/
def hosts : ∀ x : Q ⊕ X, E.σ → Comp X (fun _ => Y) (SumR R (fun _ => Y) x × E.σ)
  | .inl q, s => .sample (E.answer q s) .pure
  | .inr x, s => .query x fun y => .pure (y, s)

/-- The distinguisher with its environment inside. -/
noncomputable def inside (D : Prog (Q ⊕ X) (Two R fun _ => Y) Prop) : Comp X (fun _ => Y) Bool :=
  .sample E.start fun s => ((up₂ D).sim (hosts E) s).bind fun o => .pure (decide o.1)

variable [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]

/-- The PRF game for a fixed function family. The note keeps the sign. -/
theorem prf_eq [i : DecidableEq X] (F : K → X → Y) (D) : |prf E (fun k x => pure (F k x)) D| =
    (adv (prfReal (unif K) F (inside E D)) (prfIdeal (inside E D))).toReal := by
  obtain rfl : i = fun _ _ => propDecidable _ := Subsingleton.elim ..
  have real (k) (D : Prog (Q ⊕ X) (Two R fun _ => Y) Prop) (s) : (up (D.via (R' := R) fun | .inl y => call y | .inr x => pure (F k x))).run E.answer s =
      ((up₂ D).sim (hosts E) s).eval (F k) := by
    induction D generalizing s with
    | ask x f ih => cases x <;> simp [Prog.via, up₂, Comp.sim, hosts, Comp.bind, Comp.eval, ← ih, call, pure, Prog.bind, up, Comp.run]
    | _ => simp_all [Prog.via, up, up₂, Comp.sim, Comp.run, Comp.eval]
  have ideal (D : Prog (Q ⊕ X) (Two R fun _ => Y) Prop) (s) (L : Log X fun _ => Y) :
      ((up (D.serve (keeps fun _ => unif Y) L.get)).run E.answer s).map (·.1.1) =
        (((up₂ D).sim (hosts E) s).run (ro (Sylvanite.unif _)) L).map (·.1.1) := by
    induction D generalizing s L with
    | ret a => simp [Prog.serve, up, up₂, Comp.sim, Comp.run, PMF.pure_map]
    | draw p f ih => simp [Prog.serve, up, up₂, Comp.sim, Comp.run, PMF.map_bind, ih]
    | ask x f ih =>
      rcases x with q | x
      · simp only [up₂, Comp.sim, hosts, Comp.bind, Comp.run, PMF.map_bind, ← ih]; exact PMF.map_bind ..
      · simp only [Prog.serve, keeps, up₂, Comp.sim, hosts, Comp.bind, Comp.run, PMF.map_bind, ro]
        cases h : L.get x with
        | some v => simp only [PMF.pure_bind]; exact ih v s L
        | none =>
          simp only [PMF.bind_map, Function.comp_def, ← ih, ← get_cons]
          exact PMF.map_bind ..
  rw [adv_toReal, prf, pr_eq, pr_eq]
  congr 4
  · simp only [up_bind, up_sample, bit, Comp.bind, law_sample, prfReal, inside, Comp.eval, eval_bind]
    congr; funext k
    simp only [law, run_bind, Comp.run, PMF.map_bind, PMF.pure_map]
    congr; funext s; congr 1; exact real k D s
  · simp only [aside, up_map, bit, bind_assoc, Comp.bind, law, prfIdeal, rom, inside, Comp.run, run_bind, PMF.map_bind, PMF.pure_map]
    congr; funext s
    have := congrArg (PMF.map fun P : Prop => decide P) (ideal D s [])
    rw [PMF.map_comp, PMF.map_comp] at this
    exact this
end

/-- A mechanism of the note, whose decapsulation always gives a key. -/
def kem {K : Type} (X : Common.Kem Q R K) : Games.Kem Q R K X.EK X.DK X.CT :=
  ⟨up X.keygen, fun ek => up (X.encaps ek), fun dk c => (up (X.decaps dk c)).bind fun k => .pure (some k)⟩

/-- IND-CCA is the standard game with an empty first phase (`Kem.cca_bias`). The note keeps the sign. -/
theorem cca_eq {K : Type} [Fintype K] [Nonempty K] (X : Common.Kem Q R K) (E : Env Q R) (D) :
    let D' := fun ek c k => bit (up₂ (D (ek, c, k)))
    |X.cca E D| = (adv (law E ((kem X).world D' true)) (law E ((kem X).world D' false))).toReal := by
  intro D'
  have e (dk : X.DK) (c : X.CT) (p : Prog (Q ⊕ X.CT) (Two R fun _ => Option K) Prop) :
      up (p.via (R' := R) fun | .inl y => call y | .inr y => if y = c then pure none else some <$> X.decaps dk y) =
        (up₂ p).subst ((kem X).opener dk (some c)) := by
    induction p with
    | ask x k ih =>
      rcases x with x | y
      · exact congrArg (Comp.query x) (funext ih)
      · refine (up_bind _ _).trans (congrArg₂ _ ?_ (funext ih))
        by_cases h : y = c <;> simp [Kem.opener, kem, h, up_map, up_pure]
    | _ => simp_all [Prog.via, up, up₂, Comp.subst]
  rw [adv_toReal, Common.Kem.cca]
  simp only [pr_eq, up_bind, up_sample, bit, bind_assoc, Comp.bind, Kem.world, D', subst_bind, Comp.subst]
  simp only [← e]; rfl

end Games.N000001
