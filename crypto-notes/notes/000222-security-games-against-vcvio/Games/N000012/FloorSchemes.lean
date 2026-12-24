import Games.N000012.FloorQueries
/-! Note 000012, signature floors: every scheme whose algorithms roll dice and ask a finite oracle is a scheme of the note. -/
open Sylvanite ENNReal PlainSigFloors
open scoped Classical
set_option linter.unusedSectionVars false
namespace Games.N000012.Floors
variable {X Y M SK PK S α : Type}

/-- All dice that a program can roll. -/
def Coins : Dice X (fun _ => Y) α → Type
  | .pure _ => Unit
  | .unif n k => Fin (n + 1) × ∀ i, Coins (k i)
  | .query _ k => ∀ y, Coins (k y)

instance Coins.nonempty (d : Dice X (fun _ => Y) α) : Nonempty (Coins d) := by
  induction d <;> unfold Coins <;> infer_instance

instance Coins.finite [Finite Y] (d : Dice X (fun _ => Y) α) : Finite (Coins d) := by
  induction d <;> unfold Coins <;> infer_instance

noncomputable instance [Finite Y] (d : Dice X (fun _ => Y) α) : Fintype (Coins d) := Fintype.ofFinite _

/-- The decision tree that is left when the dice are fixed. -/
def fixed : (d : Dice X (fun _ => Y) α) → Coins d → Q X Y α
  | .pure a, _ => .ret a
  | .unif _ k, r => fixed (k r.1) (r.2 r.1)
  | .query x k, r => .ask x fun y => fixed (k y) (r y)

theorem fixed_depth (d : Dice X (fun _ => Y) α) (r n) (h : (dice d).QBound n) : (fixed d r).Depth n := by
  induction d generalizing n with
  | pure a => trivial
  | unif m k ih => exact ih _ _ _ (cost_sample.1 h _)
  | query x k ih => exact ⟨(cost_query.1 h).1, fun y => ih y _ _ ((cost_query.1 h).2 y)⟩

theorem calls_card (t : Q X Y α) (f n) (h : t.Depth n) : (t.calls f).toFinset.card ≤ n := by
  refine (List.toFinset_card_le _).trans ?_
  induction t generalizing n with
  | ret a => exact Nat.zero_le _
  | ask x k ih => have := ih _ _ (h.2 (f x)); have := h.1; simp only [Q.calls, List.length_cons]; omega

theorem unif_pi {ι : Type} {β : ι → Type} [Fintype ι] [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [Fintype (∀ i, β i)] (i : ι)
    (φ : β i → PMF α) : ((PMF.uniformOfFintype (∀ i, β i)).bind fun g => φ (g i)) = (PMF.uniformOfFintype (β i)).bind φ := by
  have := table_update (unif β) i fun g => φ (g i)
  simp only [Function.update_self, PMF.bind_const, table_unif] at this
  convert this.symm

theorem unif_prod {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] [Fintype (A × B)] (φ : A × B → PMF α) :
    (PMF.uniformOfFintype (A × B)).bind φ = (PMF.uniformOfFintype A).bind fun a => (PMF.uniformOfFintype B).bind fun b => φ (a, b) := by
  ext x
  have : Fintype.card (A × B) = Fintype.card A * Fintype.card B := by convert Fintype.card_prod A B
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, ENNReal.tsum_prod', this, Nat.cast_mul, ENNReal.tsum_mul_left]
  rw [ENNReal.mul_inv (.inr (natCast_ne_top _)) (.inl (natCast_ne_top _)), mul_assoc]

variable [Fintype X] [Fintype Y]

theorem eval_fixed (d : Dice X (fun _ => Y) α) (f : X → Y) :
    ((PMF.uniformOfFintype (Coins d)).bind fun r => PMF.pure ((fixed d r).run f)) = (dice d).eval f := by
  induction d with
  | pure a => exact PMF.bind_const _ (PMF.pure a)
  | unif n k ih =>
    refine (@unif_prod _ (Fin (n + 1)) (∀ i, Coins (k i)) _ _ _ _ (_) _).trans (congrArg _ (funext fun i => ?_))
    exact (unif_pi (β := fun i => Coins (k i)) i fun r => PMF.pure ((fixed (k i) r).run f)).trans (ih i)
  | query x k ih =>
    exact (@unif_pi _ Y (fun y => Coins (k y)) _ _ _ (_) (f x) fun r => PMF.pure ((fixed (k (f x)) r).run f)).trans (ih (f x))

/-- A scheme whose algorithms roll dice. -/
structure DiceScheme (X Y M PK SK S : Type) where
  keygen : Dice X (fun _ => Y) (PK × SK)
  sign : PK → SK → M → Dice X (fun _ => Y) S
  verify : PK → M → S → Dice X (fun _ => Y) Bool

noncomputable def DiceScheme.layer (D : DiceScheme X Y M PK SK S) : Games.Scheme X (fun _ => Y) M PK SK S :=
  ⟨dice D.keygen, fun pk sk m => dice (D.sign pk sk m), fun pk m s => dice (D.verify pk m s)⟩

variable [Fintype M] [Nonempty M] [Fintype PK] [Fintype SK] [Fintype S] [Nonempty Y] (D : DiceScheme X Y M PK SK S)

/-- The same scheme in the form of the note, over a uniform oracle. -/
noncomputable def DiceScheme.normal : CScheme X Y M (Coins (D.keygen.bind fun k => .pure (k, k.1)))
    (∀ p : PK × SK × M, Coins (D.sign p.1 p.2.1 p.2.2)) (∀ p : PK × M × S, Coins (D.verify p.1 p.2.1 p.2.2)) (PK × SK) PK S where
  μ _ := Law.unif Y
  coin0 := Law.unif _
  coin := Law.unif _
  coinV := Law.unif _
  Gen := fixed _
  Sign k m r := fixed _ (r (k.1, k.2, m))
  Ver pk m s r := fixed _ (r (pk, m, s))

theorem normal_keygen (f) : (scheme D.normal).keygen.eval f = (D.layer.keygen.eval f).bind fun k => PMF.pure (k.1, k) := by
  have := congrArg (PMF.bind · fun k => PMF.pure k.swap) (eval_fixed (D.keygen.bind fun k => .pure (k, k.1)) f)
  simpa [scheme, DiceScheme.normal, DiceScheme.layer, Comp.eval, law_unif, eval_bind, eval_tree, dice_bind, dice] using this

theorem normal_sign (f pk k m) : ((scheme D.normal).sign pk k m).eval f = (D.layer.sign k.1 k.2 m).eval f := by
  simp only [scheme, DiceScheme.normal, Comp.eval, law_unif, eval_tree]
  exact (unif_pi (β := fun p : PK × SK × M => Coins (D.sign p.1 p.2.1 p.2.2)) (k.1, k.2, m)
    fun r => PMF.pure ((fixed _ r).run f)).trans (eval_fixed ..)

theorem normal_verify (f pk m s) : ((scheme D.normal).verify pk m s).eval f = (D.layer.verify pk m s).eval f := by
  simp only [scheme, DiceScheme.normal, Comp.eval, law_unif, eval_tree]
  exact (unif_pi (β := fun p : PK × M × S => Coins (D.verify p.1 p.2.1 p.2.2)) (pk, m, s)
    fun r => PMF.pure ((fixed _ r).run f)).trans (eval_fixed ..)

/-- Both forms give every forger the same chance. -/
theorem normal_forge (fresh A) : chance D.normal.μ ((scheme D.normal).forge fresh A) = rom (unif _) (D.layer.forge fresh A) true := by
  have s : ∀ f pk sk (c : Comp _ _ (M × S)) l, (c.sim ((scheme D.normal).signer pk (pk, sk)) l).eval f = (c.sim (D.layer.signer pk sk) l).eval f := by
    intro f pk sk c l
    induction c generalizing l with
    | pure a => rfl
    | sample p k ih => simp only [Comp.sim, Comp.eval, ih]
    | query q k ih => rcases q with x | m <;> simp only [Comp.sim, Scheme.signer, eval_bind, Comp.eval, ih, normal_sign]
  have μ : (fun x => law (D.normal.μ x)) = unif fun _ => Y := funext fun _ => law_unif
  simp only [chance, μ, rom_eq_table, Scheme.forge]
  congr; funext f
  simp only [eval_bind, normal_keygen, PMF.bind_bind, PMF.pure_bind, s, normal_verify]

/-- The chance that a signature on a uniform message verifies. -/
noncomputable def DiceScheme.completeness : ℝ≥0∞ := rom (unif _) (D.layer.keygen.bind fun k =>
  .sample (PMF.uniformOfFintype M) fun m => (D.layer.sign k.1 k.2 m).bind (D.layer.verify k.1 m)) true

theorem normal_alpha : ENNReal.ofReal D.normal.alpha = D.completeness := by
  have μ : (fun x => law (D.normal.μ x)) = unif fun _ => Y := funext fun _ => law_unif
  simp only [alpha_eq, chance, μ, rom_eq_table, DiceScheme.completeness]
  congr; funext f
  simp only [eval_bind, normal_keygen, PMF.bind_bind, PMF.pure_bind, Comp.eval, normal_sign, normal_verify]

/-- The floor on verifier queries in the terms of the layer alone: key generation asks at most `g` queries, signing `s`, verifying `v`. -/
theorem queries_dice (d : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ c lam0 : ℝ, 0 < c ∧
    ∀ (X Y M PK SK S : Type) [Fintype X] [Fintype Y] [Nonempty Y] [Fintype M] [Nonempty M] [Fintype PK] [Fintype SK] [Fintype S]
      (D : DiceScheme X Y M PK SK S) (g s v qs : ℕ) (lam : ℝ), lam0 ≤ lam → PolyRange d ε lam g (s + v) qs M →
      D.layer.keygen.QBound g → (∀ pk sk m, (D.layer.sign pk sk m).QBound s) → (∀ pk m σ, (D.layer.verify pk m σ).QBound v) →
      1 / 2 ≤ D.completeness →
      (∀ (A : PK → Dice _ _ _) (T : ℕ), 1 ≤ T → (∀ pk, (dice (A pk)).Cost signs qs ∧ (dice (A pk)).QBound T) →
        rom (unif _) (D.layer.euf fun pk => dice (A pk)) true ≤ ENNReal.ofReal (T / 2 ^ lam)) →
      c * lam ^ 2 / Real.logb 2 lam ^ 2 ≤ v := by
  obtain ⟨c, lam0, hc, h⟩ := queries d ε hε
  refine ⟨c, lam0, hc, fun X Y M PK SK S _ _ _ _ _ _ _ _ D g s v qs lam h0 hr hg hs hv ha hl =>
    h _ _ _ _ _ _ _ _ _ D.normal g (s + v) v qs lam h0 hr (fun r => ⟨fun r0 f => ?_, fun r0 f ρ => ?_, fun r0 f ρ => ?_⟩) ?_ ?_⟩
  · refine calls_card _ _ _ (fixed_depth _ _ _ ?_)
    rw [dice_bind]
    change (dice D.keygen).QBound g at hg
    generalize dice D.keygen = p at hg
    clear hr
    induction hg with
    | pure a n => exact .pure _ _
    | query q k n _ ih => exact .query _ _ _ ih
    | sample p k n _ ih => exact .sample _ _ _ ih
  · exact (Finset.card_union_le ..).trans (add_le_add (calls_card _ _ _ (fixed_depth _ _ _ (hs ..))) (calls_card _ _ _ (fixed_depth _ _ _ (hv ..))))
  · exact calls_card _ _ _ (fixed_depth _ _ _ (hv ..))
  · rw [← normal_alpha, le_ofReal_iff_toReal_le (by simp) (not_lt.1 fun n => by simp [ofReal_of_nonpos n.le] at ha)] at ha
    simpa using ha
  · exact fun A T hT hA => (normal_forge D _ _).trans_le (hl A T hT hA)

end Games.N000012.Floors
