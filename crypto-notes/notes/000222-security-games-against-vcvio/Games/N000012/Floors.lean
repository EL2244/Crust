import SignatureFloors.PolynomialCostStatements
import Games.Layer.Table
import Games.Layer.Coins
/-! Note 000012, signature floors: decision trees, finite laws and the unforgeability game against the layer. -/
open Sylvanite ENNReal PlainSigFloors
open scoped Classical
set_option linter.unusedSectionVars false
namespace Games.N000012.Floors
variable {X Y M R0 R C SK PK S Ω α : Type}

/-- A finite law as a `PMF`. -/
noncomputable def law [Fintype Ω] (L : Law Ω) : PMF Ω :=
  PMF.ofFintype (fun ω => ENNReal.ofReal (L.p ω)) (by rw [← ofReal_sum_of_nonneg fun ω _ => L.nonneg ω, L.sum_one, ofReal_one])

theorem E_nonneg [Fintype Ω] (L : Law Ω) {g : Ω → ℝ} (h : ∀ ω, 0 ≤ g ω) : 0 ≤ L.E g :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (L.nonneg ω) (h ω)

/-- `Law.E` is the expectation. -/
theorem ofReal_E [Fintype Ω] (L : Law Ω) {g : Ω → ℝ} (h : ∀ ω, 0 ≤ g ω) :
    ENNReal.ofReal (L.E g) = Ex (law L) fun ω => ENNReal.ofReal (g ω) := by
  rw [Law.E, ofReal_sum_of_nonneg fun ω _ => mul_nonneg (L.nonneg ω) (h ω), Ex, tsum_fintype]
  exact Finset.sum_congr rfl fun ω _ => ofReal_mul (L.nonneg ω)

theorem law_pi [Fintype X] [Fintype Y] (μ : X → Law Y) : law (Law.pi μ) = table fun x => law (μ x) := by
  ext f; exact ofReal_prod_of_nonneg fun x _ => (μ x).nonneg _

theorem law_unif [Fintype M] [Nonempty M] : law (Law.unif M) = PMF.uniformOfFintype M := by
  ext m; simp [law, Law.unif, ofReal_inv_of_pos (Nat.cast_pos.2 (Fintype.card_pos (α := M)))]

/-- A decision tree as a program. -/
def tree : Q X Y α → Comp X (fun _ => Y) α
  | .ret a => .pure a
  | .ask x k => .query x fun y => tree (k y)

theorem eval_tree (t : Q X Y α) (f : X → Y) : (tree t).eval f = PMF.pure (t.run f) := by
  induction t <;> simp_all [tree, Comp.eval, Q.run]

/-- Depth is the query bound. -/
theorem depth_iff (t : Q X Y α) (n : ℕ) : t.Depth n ↔ (tree t).QBound n := by
  induction t generalizing n with
  | ret a => exact ⟨fun _ => .pure _ _, fun _ => trivial⟩
  | ask x k ih => simp only [Q.Depth, tree, cost_query, ih]

/-- A forger of the note as a program; one that gives up outputs `o`. -/
noncomputable def up (o : M × S) : PlainSigFloors.Forger X Y M S → Comp (X ⊕ M) (SumR (fun _ => Y) fun _ => S) (M × S)
  | .giveup => .pure o
  | .out m s => .pure (m, s)
  | .query x k => .query (.inl x) fun y => up o (k y)
  | .sign m k => .query (.inr m) fun s => up o (k s)
  | @Forger.coin _ _ _ _ _ _ L k => .sample (law L) fun ω => up o (k ω)

/-- A program with dice as a forger of the note. -/
noncomputable def back : Dice (X ⊕ M) (SumR (fun _ => Y) fun _ => S) (M × S) → PlainSigFloors.Forger X Y M S
  | .pure o => .out o.1 o.2
  | .unif n k => .coin _ (Law.unif (Fin (n + 1))) fun i => back (k i)
  | .query (.inl x) k => .query x fun y => back (k y)
  | .query (.inr m) k => .sign m fun s => back (k s)

theorem up_back (o : M × S) (d : Dice (X ⊕ M) (SumR (fun _ => Y) fun _ => S) (M × S)) : up o (back d) = dice d := by
  induction d with
  | pure a => rfl
  | unif n k ih => simp only [back, up, dice, law_unif, ih]
  | query q k ih => rcases q with x | m <;> exact congrArg (Comp.query _) (funext ih)

/-- The budget: `N` signing queries, `T` queries in all. -/
theorem cost_iff (o : M × S) (B : PlainSigFloors.Forger X Y M S) (N T : ℕ) :
    B.Cost N T ↔ (up o B).Cost signs N ∧ (up o B).QBound T := by
  induction B generalizing N T with
  | giveup => exact ⟨fun _ => ⟨.pure _ _, .pure _ _⟩, fun _ => trivial⟩
  | out m s => exact ⟨fun _ => ⟨.pure _ _, .pure _ _⟩, fun _ => trivial⟩
  | query x k ih => simp only [Forger.Cost, up, cost_query, ih, signs, forall_and]; simp; tauto
  | sign m k ih => simp only [Forger.Cost, up, cost_query, ih, signs, forall_and]; simp; tauto
  | coin Ω L k ih => simp only [Forger.Cost, up, cost_sample, ih, forall_and]

/-- The forger never gives up. -/
def Tries : PlainSigFloors.Forger X Y M S → Prop
  | .giveup => False
  | .out _ _ => True
  | .query _ k => ∀ y, Tries (k y)
  | .sign _ k => ∀ s, Tries (k s)
  | @Forger.coin _ _ _ _ _ _ _ k => ∀ ω, Tries (k ω)

theorem tries_back (d : Dice (X ⊕ M) (SumR (fun _ => Y) fun _ => S) (M × S)) : Tries (back d) := by
  induction d with
  | pure a => trivial
  | unif n k ih => exact ih
  | query q k ih => rcases q with x | m <;> exact ih

variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R] [Fintype C]

/-- A scheme of the note as a scheme of the layer: each algorithm draws its coin and follows its tree. -/
noncomputable def scheme (sc : CScheme X Y M R0 R C SK PK S) : Games.Scheme X (fun _ => Y) M PK SK S where
  keygen := .sample (law sc.coin0) fun r => (tree (sc.Gen r)).bind fun k => .pure k.swap
  sign _ sk m := .sample (law sc.coin) fun r => tree (sc.Sign sk m r)
  verify pk m s := .sample (law sc.coinV) fun c => tree (sc.Ver pk m s c)

/-- The chance that `c` returns true when the oracle is the note's. -/
noncomputable abbrev chance (μ : X → Law Y) (c : Comp X (fun _ => Y) Bool) : ℝ≥0∞ := rom (fun x => law (μ x)) c true

theorem forges_nonneg (sc : PlainSigFloors.Scheme X Y M R0 R SK PK S) (sk pk f B l) : 0 ≤ sc.forges sk pk f B l := by
  induction B generalizing l with
  | giveup => exact le_rfl
  | out m s => unfold Scheme.forges ind; split <;> simp
  | query x k ih => exact ih ..
  | sign m k ih => exact E_nonneg _ fun _ => ih ..
  | coin Ω L k ih => exact E_nonneg _ fun _ => ih ..

theorem Ex_comm {β} (p : PMF α) (q : PMF β) (g : α → β → ℝ≥0∞) : (Ex p fun a => Ex q (g a)) = Ex q fun b => Ex p fun a => g a b := by
  simp only [Ex, ← ENNReal.tsum_mul_left, mul_left_comm (p _)]; exact ENNReal.tsum_comm

theorem Ex_mono (p : PMF α) {f g : α → ℝ≥0∞} (h : ∀ a, f a ≤ g a) : Ex p f ≤ Ex p g :=
  ENNReal.tsum_le_tsum fun a => mul_le_mul_right (h a) _

theorem forges_le (sc : CScheme X Y M R0 R C SK PK S) (o sk pk f c) (B : PlainSigFloors.Forger X Y M S) (l : List (M × S)) :
    let v := Ex (((up o B).sim ((scheme sc).signer pk sk) l).eval f) fun r =>
      if decide (r.1.1 ∉ r.2.map Prod.fst) && (sc.Ver pk r.1.1 r.1.2 c).run f then 1 else 0
    let u := ENNReal.ofReal ((sc.fix c).forges sk pk f B (l.map Prod.fst))
    u ≤ v ∧ (Tries B → u = v) := by
  induction B generalizing l with
  | giveup => exact ⟨by simp [Scheme.forges], False.elim⟩
  | out m s =>
    refine (fun h => ⟨h.le, fun _ => h⟩) ?_
    simp only [up, Comp.sim, Comp.eval, Ex_pure, Bool.and_eq_true, decide_eq_true_eq]
    change ENNReal.ofReal (ind (m ∉ l.map Prod.fst ∧ (sc.Ver pk m s c).run f = true)) = _
    by_cases h : m ∉ l.map Prod.fst ∧ (sc.Ver pk m s c).run f = true
    · rw [ind, if_pos h, if_pos h, ofReal_one]
    · rw [ind, if_neg h, if_neg h, ofReal_zero]
  | query x k ih => exact ⟨(ih _ l).1, fun h => (ih _ l).2 (h _)⟩
  | sign m k ih =>
    simp only [Scheme.forges, ofReal_E _ fun _ => forges_nonneg .., up, Comp.sim, Scheme.signer, scheme, eval_bind, Comp.eval,
      eval_tree, Ex_bind, Ex_pure]
    exact ⟨Ex_mono _ fun r => (ih _ ((m, _) :: l)).1, fun h => congrArg _ (funext fun r => (ih _ ((m, _) :: l)).2 (h _))⟩
  | coin Ω L k ih =>
    simp only [Scheme.forges, ofReal_E _ fun _ => forges_nonneg .., up, Comp.sim, Comp.eval, Ex_bind]
    exact ⟨Ex_mono _ fun r => (ih r l).1, fun h => congrArg _ (funext fun r => (ih r l).2 (h _))⟩

/-- The note's game is the layer's; a forger that gives up can only gain by trying `o`. -/
theorem euf_up (sc : CScheme X Y M R0 R C SK PK S) (o) (B : PK → PlainSigFloors.Forger X Y M S) :
    ENNReal.ofReal (sc.euf B) ≤ chance sc.μ ((scheme sc).euf fun pk => up o (B pk)) ∧
      ((∀ pk, Tries (B pk)) → ENNReal.ofReal (sc.euf B) = chance sc.μ ((scheme sc).euf fun pk => up o (B pk))) := by
  have e : chance sc.μ ((scheme sc).euf fun pk => up o (B pk)) = Ex (law sc.coinV) fun c => Ex (law sc.coin0) fun r0 =>
      Ex (law (Law.pi sc.μ)) fun f => Ex (((up o (B ((sc.fix c).pk r0 f))).sim ((scheme sc).signer ((sc.fix c).pk r0 f) ((sc.fix c).sk r0 f)) []).eval f)
        fun r => if decide (r.1.1 ∉ r.2.map Prod.fst) && (sc.Ver ((sc.fix c).pk r0 f) r.1.1 r.1.2 c).run f then 1 else 0 := by
    simp only [chance, rom_eq_table, ← law_pi, Games.Scheme.euf, Scheme.forge, true_eq_Ex, Ex_bind, eval_bind]
    conv_lhs => simp only [scheme, Comp.eval, eval_bind, eval_tree, Ex_bind, Ex_pure]
    rw [Ex_comm, Ex_comm (law sc.coinV)]
    refine congrArg _ (funext fun r0 => ?_)
    rw [Ex_comm (law sc.coinV)]
    exact congrArg _ (funext fun f => Ex_comm ..)
  rw [e]
  simp only [CScheme.euf, PlainSigFloors.Scheme.euf, Scheme.EW, ofReal_E _ fun _ => forges_nonneg ..,
    ofReal_E _ fun _ => E_nonneg _ fun _ => forges_nonneg .., ofReal_E _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => forges_nonneg ..]
  exact ⟨Ex_mono _ fun c => Ex_mono _ fun r0 => Ex_mono _ fun f => (forges_le sc o _ _ f c _ []).1, fun h =>
    congrArg _ (funext fun c => congrArg _ (funext fun r0 => congrArg _ (funext fun f => (forges_le sc o _ _ f c _ []).2 (h _))))⟩

/-- Every forger with dice wins the layer's game with the chance that the note's game gives it. -/
theorem euf_back (sc : CScheme X Y M R0 R C SK PK S) (A : PK → Dice (X ⊕ M) (SumR (fun _ => Y) fun _ => S) (M × S)) [Nonempty S] :
    ENNReal.ofReal (sc.euf fun pk => back (A pk)) = chance sc.μ ((scheme sc).euf fun pk => dice (A pk)) := by
  simpa only [up_back] using (euf_up sc (Classical.arbitrary _) fun pk => back (A pk)).2 fun _ => tries_back _

/-- Level `lam` for `qs` signatures in the layer's game, against programs with dice. -/
def Level (sc : CScheme X Y M R0 R C SK PK S) (lam : ℝ) (qs : ℕ) : Prop :=
  ∀ (A : PK → Dice (X ⊕ M) (SumR (fun _ => Y) fun _ => S) (M × S)) (T : ℕ), 1 ≤ T →
    (∀ pk, (dice (A pk)).Cost signs qs ∧ (dice (A pk)).QBound T) →
    chance sc.μ ((scheme sc).euf fun pk => dice (A pk)) ≤ ENNReal.ofReal (T / 2 ^ lam)

theorem law_nonempty [Fintype Ω] (L : Law Ω) : Nonempty Ω := ⟨(law L).support_nonempty.choose⟩

/-- The note's level is the level in the layer's game. -/
theorem level_iff (sc : CScheme X Y M R0 R C SK PK S) (lam : ℝ) (qs : ℕ) : HasLevel sc.euf lam qs ↔ Level sc lam qs := by
  obtain ⟨r0⟩ := law_nonempty sc.coin0
  obtain ⟨r⟩ := law_nonempty sc.coin
  obtain ⟨f⟩ := law_nonempty (Law.pi sc.μ)
  have : Nonempty S := ⟨(sc.Sign ((sc.Gen r0).run f).1 (Classical.arbitrary M) r).run f⟩
  let o : M × S := Classical.arbitrary _
  refine ⟨fun h A T hT hA => ?_, fun h B T hT hB => ?_⟩
  · rw [← euf_back]
    exact ofReal_le_ofReal (h _ T hT fun pk => (cost_iff o ..).2 (by simpa only [up_back] using hA pk))
  · obtain ⟨d, hd, le⟩ := (scheme sc).exists_fix (fun x => law (sc.μ x)) _ fun pk => up o (B pk)
    exact (ofReal_le_ofReal_iff (by positivity)).1 ((euf_up sc o B).1.trans (le.trans (h d T hT fun pk =>
      ⟨(hd pk).cost ((cost_iff o ..).1 (hB pk)).1, (hd pk).cost ((cost_iff o ..).1 (hB pk)).2⟩)))

/-- Completeness: the chance that a signature on a uniform message verifies. -/
theorem alpha_eq (sc : CScheme X Y M R0 R C SK PK S) : ENNReal.ofReal sc.alpha = chance sc.μ ((scheme sc).keygen.bind fun k =>
    .sample (PMF.uniformOfFintype M) fun m => ((scheme sc).sign k.1 k.2 m).bind ((scheme sc).verify k.1 m)) := by
  have i : ∀ p, 0 ≤ ind p := fun p => by unfold ind; split <;> simp
  have prod : ∀ (a : Law M) (b : Law R) g, (a.prod b).E g = a.E fun m => b.E fun r => g (m, r) := fun a b g => by
    simp [Law.E, Law.prod, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  simp only [CScheme.alpha, Scheme.alpha, Scheme.EW, Scheme.rho, prod]
  rw [ofReal_E _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => i _]
  simp only [ofReal_E _ fun _ => i _, ofReal_E _ fun _ => E_nonneg _ fun _ => i _, ofReal_E _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => i _,
    ofReal_E _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => i _, law_unif]
  simp only [chance, rom_eq_table, ← law_pi, true_eq_Ex, Ex_bind, eval_bind, scheme, Comp.eval, eval_tree, Ex_pure]
  rw [Ex_comm (law (Law.pi sc.μ))]
  refine (Ex_comm _ (law sc.coin0) _).trans (congrArg _ (funext fun r0 => ?_))
  refine (Ex_comm _ (law (Law.pi sc.μ)) _).trans (congrArg _ (funext fun f => ?_))
  refine (Ex_comm _ _ _).trans (congrArg _ (funext fun m => ?_))
  refine (Ex_comm _ (law sc.coin) _).trans (congrArg _ (funext fun r => congrArg _ (funext fun c => ?_)))
  simp only [ind, Scheme.Acc, Scheme.verT, CScheme.fix, Scheme.pk, Scheme.sk, Prod.swap]
  split <;> simp [*]

/-- A scheme with a verifier without coins. -/
noncomputable def plain (sc : PlainSigFloors.Scheme X Y M R0 R SK PK S) : CScheme X Y M R0 R Unit SK PK S :=
  ⟨sc.μ, sc.coin0, sc.coin, Law.unif Unit, sc.Gen, sc.Sign, fun k m s _ => sc.Ver k m s⟩

theorem plain_euf (sc : PlainSigFloors.Scheme X Y M R0 R SK PK S) : (plain sc).euf = sc.euf := by
  funext B; simp [CScheme.euf, Law.E, plain, Law.unif, CScheme.fix]

end Games.N000012.Floors
