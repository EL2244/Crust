import Games.Layer.Folded
import Games.Layer.Paths
import Games.N000010.Back
import Games.VCVio.Keyed
/-! The function `x · H(m)` of note 000010 in VCVio's experiments for a PRF. -/
open OracleComp OracleSpec Sylvanite References.Oracle PRFScheme Games.Rational
open Frm.Mod (smul)
namespace Games.N000010
noncomputable local instance (priority := high) alike {α : Type} : DecidableEq α := fun a b => Classical.propDecidable (a = b)
variable {K G In HX : Type} [Lean.Grind.CommRing K] [Frm.Mod K G] [Fintype G] [Nonempty G] [SampleableType G]
  (gen : Skel.Dist K) (g : G) (enc : G → In → HX) (k₀ : K) (S : Finset HX)

/-- The key holds `x` and the table of `H` on the finite set `S`, outside of which `H` is constant. The function gives the public key `x · g`, values of `H` and values `x · H(m)`. -/
noncomputable def blsPrf : PRFScheme (K × (S → G)) (Unit ⊕ HX ⊕ In) G where
  keygen := do
    let x ← VCVio.ofCoins (toDice (Q := Empty) (fun _ => nofun) k₀ (.coin gen .ret : Prog Empty Empty K))
    (x, ·) <$> anyOf (S → G)
  eval k := folded (smul · g) (fun x H m => smul x (H (enc (smul x g) m))) (k.1, beyond S k.2)

/-- The difference of VCVio's two experiments, whose absolute value is `prfAdvantage`. -/
noncomputable def gap (A : PRFAdversary (Unit ⊕ HX ⊕ In) G) : ℝ :=
  (Pr[= true | (blsPrf gen g enc k₀ S).prfRealExp A]).toReal - (Pr[= true | prfIdealExp A]).toReal

theorem abs_gap (A) : |gap gen g enc k₀ S A| = (blsPrf gen g enc k₀ S).prfAdvantage A := by
  simp only [gap, prfAdvantage, ProbComp.boolDistAdvantage, evalDist_apply_singleton]

/-- VCVio's bound on queries, where a value of `H` costs `w`, a value of the function `m`, and dice and the public key nothing. -/
def Costs (A : PRFAdversary (Unit ⊕ HX ⊕ In) G) (w m n : ℕ) : Prop :=
  let c : ℕ ⊕ Unit ⊕ HX ⊕ In → ℕ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => w) fun _ => m))
  A.IsQueryBound n (fun t b => c t ≤ b) fun t b => b - c t

theorem costs_iff (A : PRFAdversary (Unit ⊕ HX ⊕ In) G) (w m n) : Costs A w m n ↔
    (dice (VCVio.toDice (R := fun _ => G) A)).Cost (Sum.elim (fun _ => 0) (Sum.elim (fun _ => w) fun _ => m)) n := by
  rw [VCVio.dice_toDice, VCVio.comp_fair]; exact cost_iff (R := fun _ => G) _ A n

theorem law_ext {α : Type} {p q : PMF α}
    (h : ∀ a, Ex p (fun x => .ofReal (ind (decide (x = a)) : ℚ)) = Ex q fun x => .ofReal (ind (decide (x = a)) : ℚ)) : p = q := by
  ext a; simpa [Ex, ind, apply_ite] using h a

theorem ideal_eq (d : Dice (Unit ⊕ HX ⊕ In) (fun _ => G) Bool) : Pr[= true | prfIdealExp (VCVio.ofDice d)] = prfIdeal (dice d) true := by
  rw [pr_law, VCVio.prfIdeal_eq]; erw [VCVio.toDice_ofDice]

variable {u : List G} (hn : u.Nodup) (ha : ∀ y, y ∈ u) (hg : gen.mass = 1)
include hn ha hg

omit hn ha [SampleableType G] in
theorem key_law : lawOf (blsPrf gen g enc k₀ S).keygen = (law k₀ gen).bind fun k => (PMF.uniformOfFintype (S → G)).map (k, ·) := by
  simp only [blsPrf, lawOf, liftM_bind]
  refine congrArg₂ PMF.bind ?_ (funext fun k => (law_map ..).trans (by rw [law_uniform]))
  refine (VCVio.law_ofCoins (roll .pure (.pure k₀) gen.atoms 1)).trans ((eval_eq_run ..).trans (law_ext fun a => ?_))
  rw [← (mean_law k₀ gen _).eq hg, Rational.Ex_map]
  have := (roll_le (S := Faest.Sig.empty) (τ := Unit) (fun q (s : Unit) => PMF.pure (nomatch q, s)) () (fun r => .ofReal (ind (decide (r.1 = a)) : ℚ))
    .pure (.pure k₀) gen).eq (.inl hg)
  simp only [dice, Comp.run, Rational.Ex_pure] at this
  rw [this]; congr; funext q; exact nomatch q

theorem real_eq (hu : u ≠ []) (d : Dice (Unit ⊕ HX ⊕ In) (fun _ => G) Bool) {C} (h : ∀ p, Rolls (C p))
    (e : ∀ (K : Type) key F, prfReal (K := K) key F (dice d) = prfReal key F (flat some C)) : ∃ S₀, ∀ S ⊇ S₀,
    Pr[= true | (blsPrf gen g enc k₀ S).prfRealExp (VCVio.ofDice d)] = real (Frm.Ev.bls gen g enc).alg k₀ none u hu C := by
  let F (k m) := dice (toDice (R := fun _ => G) (fun _ => id) none ((Frm.Ev.bls gen g enc).alg.eval k m))
  have hF (x H m) : (F x m).eval H = PMF.pure (some (smul x (H (enc (smul x g) m)))) := rfl
  have rolls : Rolls (withKey (law k₀ gen) (smul · g) F C) :=
    .sample (((Rolls.dice _).run (fun q => nomatch q) _).map _) fun _ => (h _).subst (by rintro (q | m); exacts [.query _ .pure, .dice _])
  obtain ⟨S₀, r⟩ := flat_real (law k₀ gen) (smul · g) (ι := some) (f := fun x H m => smul x (H (enc (smul x g) m))) hF rolls
  refine ⟨S₀, fun S le => ?_⟩
  rw [pr_law, VCVio.prfReal_eq, key_law gen g enc k₀ S hg]
  erw [VCVio.toDice_ofDice]
  rw [e, real, entry_eq u hu hn ha]
  refine Eq.trans ?_ (congrArg (· true) (r S le).symm)
  simp only [blsPrf]
  congr 3; funext k; congr 2
  exact Subsingleton.elim ..

omit hg in
theorem out_law (hu : u ≠ []) : law none ((unif u).map some) = (PMF.uniformOfFintype G).map some := law_ext fun a => by
  rw [← entry_eq u hu hn ha, Rational.Ex_map, Ex_entry, ← (mean_law _ _ _).eq ((E_map ..).trans (Skel.Dist.mass_unif hu)), mean_map]

/-- The advantage in the game of the note is a difference of two advantages in VCVio's experiments, for adversaries that run `B` within its budgets. -/
theorem bls_toVCVio (B : G → Prog (HX ⊕ In ⊕ In) (G ⊕ Option G ⊕ Option G) Bool) :
    let E := (Frm.Ev.bls gen g enc).alg
    let Z := Frm.Sec.prf E ((unif u).map some)
    ∃ A : Bool → PRFAdversary (Unit ⊕ HX ⊕ In) G,
      (∀ b, Same (VCVio.comp (R := fun _ => G) VCVio.fair (A b)) (flat some (solver ((unif u).map some) none B b))) ∧
      (∀ b w m n, (∀ p, (B p).Budget (Sum.elim (fun _ => w) fun _ => m) n) → Costs (A b) w m n) ∧ ∃ S₀, ∀ S ⊇ S₀,
      ((Z.single E u B true - Z.single E u B false : ℚ) : ℝ) = gap gen g enc k₀ S (A true) - gap gen g enc k₀ S (A false) := by
  have hu := List.ne_nil_of_mem (ha (Classical.arbitrary G))
  obtain ⟨-, hU, he⟩ := bls_premises hg g enc hu
  have rolls (b p) : Rolls (solver ((unif u).map some) none B b p) := by
    unfold solver challenged
    refine (Rolls.sim (Rolls.dice (toDice answer false (B p))) ?_ _).bind fun _ => .pure _
    have : Rolled (law none ((unif u).map some)) := ((Rolls.dice _).run (fun q => nomatch q) _).map _
    rintro (q | d | d) ⟨l, _ | c⟩ <;> cases b <;>
      first | exact .query _ fun _ => .pure _ | exact .pure _ | exact .sample this fun _ => .pure _
  have : ∀ b, Rolls (flat some (solver ((unif u).map some) none B b)) := fun b =>
    .query _ fun p => (rolls b p).subst (by rintro (q | d) <;> exact .query _ fun _ => .pure _)
  choose d hd using this
  choose S₀ r using fun b => real_eq gen g enc k₀ hn ha hg hu (d b) (rolls b) fun _ key F => by simp only [prfReal, (hd b).eval]
  refine ⟨fun b => VCVio.ofDice (d b), fun b => VCVio.comp_ofDice (d b) ▸ hd b, fun b w m n h => (costs_iff ..).2 ?_, S₀ true ∪ S₀ false, fun S le => ?_⟩
  · erw [VCVio.toDice_ofDice]
    exact (hd b).cost (flat_cost fun p => solver_cost _ _ _ w m n p (h p) b)
  · have nn (b) : (0 : ℝ) ≤ ((Frm.Sec.prf (Frm.Ev.bls gen g enc).alg ((unif u).map some)).single (Frm.Ev.bls gen g enc).alg u B b : ℚ) :=
      Rat.cast_nonneg.2 (E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _)
    have same : prfIdeal (dice (d true)) true = prfIdeal (dice (d false)) true := by
      have e (b) := ((hd b).rom (unif _)).trans (flat_ideal _ id (PMF.map_id _) _).symm
      rw [← out_law hn ha hu] at e
      exact (congrArg (· true) (e true)).trans ((withTable_challenged ..).trans (congrArg (· true) (e false)).symm)
    simp only [gap, ideal_eq, same, r _ S (Finset.subset_union_left.trans le), r _ S (Finset.subset_union_right.trans le),
      ← single_real _ _ k₀ none u hu B hg hU fun k _ => he k, ENNReal.toReal_ofReal (nn _)]
    push_cast; ring

/-- If the public key is uniform, the advantage of every adversary of VCVio that asks for `n` values is a sum of `n` advantages in the game
of the note, within the same budgets. -/
theorem bls_ofVCVio (hp : (gen.map (smul · g)).Eqv (unif u)) (A : PRFAdversary (Unit ⊕ HX ⊕ In) G) {n} (h : Costs A 0 1 n) :
    let E := (Frm.Ev.bls gen g enc).alg
    let Z := Frm.Sec.prf E ((unif u).map some)
    let B j p := back ((unif u).map some) j (unflat (·.getD g) (VCVio.toDice (R := fun _ => G) A) p)
    (∀ j w m n, Costs A w m n → ∀ p, (B j p).Budget (Sum.elim (fun _ => w) fun _ => m) n) ∧ ∃ S₀, ∀ S ⊇ S₀,
      gap gen g enc k₀ S A = ∑ j ∈ Finset.range n, ((Z.single E u (B j) true - Z.single E u (B j) false : ℚ) : ℝ) := by
  have hu := List.ne_nil_of_mem (ha (Classical.arbitrary G))
  obtain ⟨d, rfl⟩ : ∃ d, A = VCVio.ofDice (R := fun _ => G) d := ⟨_, VCVio.toDice_bijective.1 (VCVio.toDice_ofDice _).symm⟩
  refine ⟨fun j w m n h p => back_budget _ _ _ _ _ (unflat_cost ((costs_iff ..).1 h) p), ?_⟩
  rw [costs_iff] at h
  erw [VCVio.toDice_ofDice] at h ⊢
  obtain ⟨S₀, r⟩ := real_eq gen g enc k₀ hn ha hg hu d (fun p => .dice _)
    fun _ _ _ => (unflat_real (ρ := fun o : Option G => o.getD g) (fun _ => rfl) ..).symm
  have pub : (law k₀ gen).map (smul · g) = PMF.uniformOfFintype G := law_ext fun a => by
    rw [← entry_eq u hu hn ha, Ex_entry, Rational.Ex_map, ← (mean_law k₀ gen _).eq hg, ← mean_map gen (smul · g) fun x => .ofReal (ind (decide (x = a)) : ℚ),
      mean_eq _ _ fun _ => ind_nonneg _, mean_eq _ _ fun _ => ind_nonneg _, hp]
  refine ⟨S₀, fun S le => Eq.trans ?_
    (prf_back _ _ k₀ none u hu _ hg (bls_premises hg g enc hu).2.1 (bls_coinless gen g enc) fun p => unflat_cost h p)⟩
  rw [gap, r S le, ideal_eq, ← unflat_ideal (ι := some) (ρ := fun o : Option G => o.getD g) (fun _ => rfl), ← flat_ideal _ _ pub,
    ideal, entry_eq u hu hn ha, out_law hn ha hu]
  rfl

omit hn ha hg in
/-- The premises hold for a uniform key in a group of prime order, here the integers modulo 5 with the generator 2. -/
theorem bls_uniform : let u : List (Fin 5) := [0, 1, 2, 3, 4]
    u.Nodup ∧ (∀ y, y ∈ u) ∧ (unif u).mass = 1 ∧ ((unif u).map fun x => @smul (Fin 5) (Fin 5) inferInstance Frm.selfMod x 2).Eqv (unif u) := by
  refine ⟨List.nodup_finRange 5, List.mem_finRange, Skel.Dist.mass_unif nofun, fun f => (E_map ..).trans ?_⟩
  show lsum _ _ = lsum _ _
  simp only [lsum_eq, Skel.Dist.unif, List.map, List.sum_cons, List.sum_nil]
  show _ * f 0 + (_ * f 2 + (_ * f 4 + (_ * f 1 + (_ * f 3 + 0)))) = _ * f 0 + (_ * f 1 + (_ * f 2 + (_ * f 3 + (_ * f 4 + 0))))
  ring

end Games.N000010
