import Selection.Proof.Single.Main
import Games.N000008.Selection
import Games.Layer.Coins
/-! Note 000008's game with public presignatures contains existential forgery. -/
open Sylvanite Faest Selection Games.N000006
namespace Games.N000008
variable (S : Selection.Scheme) (b : Bool) {α : Type}

abbrev Signing : Faest.Sig := ⟨S.Query ⊕ Bits, SumR S.All.R fun _ => S.Signature⟩
def fns (p : Prog S.All α) : Prog S.PreSig α := p.lift (S := S.All) fun q => Prog.ask (S := S.PreSig) (.fn q)

/-- A signature from the presignature number `j` and its release, with the row of the last hash read again. `b` names the sampler. -/
def viaPre : ∀ q : (Signing S).Q, ℕ → Prog S.PreSig ((Signing S).R q × ℕ)
  | .inl q, j => .query (.fn q) fun r => .pure (r, j)
  | .inr μ, j => .query (.pre b) fun pub => .query (.fin j μ) fun r =>
    let (a, z) := r.getD (Vector.replicate _ 0, [])
    (fns S ((S.inp pub a).bind fun ι => (S.row ι μ).bind fun R => S.others (S.enc pub a μ R z))).bind fun σ => .pure (σ, j + 1)

/-- A standard forger in the game with public presignatures. -/
def toPre (A : S.PK → Prog (Signing S) (Bits × S.Signature)) : S.PreForger := fun pk =>
  ((A pk).simulate (viaPre S b) 0).bind fun o => .pure o.1

theorem eval_row (F : S.Functions) (pub a μ) : ∃ ι R, (dice (S.inp pub a)).eval F = PMF.pure ι ∧ (dice (S.row ι μ)).eval F = PMF.pure R := by
  have chain (l v) : ∃ w, (dice (S.chain pub a l v)).eval F = PMF.pure w := by
    induction l generalizing v with
    | nil => exact ⟨_, rfl⟩
    | cons j l ih => exact ih _
  have asks (ι) (l : List (Fin S.c)) : ∃ w, (dice (Prog.mapList (β := BitVec S.h) (fun c => Prog.ask (S := S.All) (.last ι μ c)) l)).eval F = PMF.pure w := by
    induction l with
    | nil => exact ⟨_, rfl⟩
    | cons j l ih => obtain ⟨w, ih⟩ := ih; exact ⟨_, by simp only [Prog.mapList, dice_bind, eval_bind, ih]; simp only [Prog.ask, dice, Comp.eval, PMF.pure_bind]; rfl⟩
  obtain ⟨w, h⟩ := chain (List.finRange S.d) (vecBits a)
  obtain ⟨l, h'⟩ := asks (S.link S.d pub a w) (List.finRange S.c)
  exact ⟨_, _, by simp only [Scheme.inp, bind, pure, dice_bind, eval_bind, h, dice, Comp.eval, PMF.pure_bind]; rfl,
    by simp only [Scheme.row, bind, pure, dice_bind, eval_bind, h', dice, Comp.eval, PMF.pure_bind]; rfl⟩

theorem sim_fns (pk w) (p : Prog S.All α) (s) : (dice (fns S p)).sim (fun q s => dice (S.preOracles pk w q s)) s = (dice p).bind fun a => .pure (a, s) := by
  rw [fns, dice_lift, sim_subst]; exact sim_pass ..

/-- For each choice of all functions, the forger wins as often as in the standard game. -/
theorem pre_eval (F : S.Functions) (A) : (dice (S.preGame (toPre S b A))).eval F = ((scheme S b).euf fun pk => dice (A pk)).eval F := by
  simp only [Scheme.preGame, toPre, Scheme.euf, Scheme.forge, bind, pure, dice_bind, dice_sim, sim_bind, eval_bind, dice, Comp.sim, Comp.eval,
    PMF.pure_bind, PMF.bind_bind, eval_sim_sim]
  refine congrArg _ (funext fun k => ?_)
  let mid : ∀ q : (Signing S).Q, List S.Presig × List (Bits × S.Signature) → PMF ((Signing S).R q × List S.Presig × List (Bits × S.Signature))
    | .inl q, u => PMF.pure (F q, u)
    | .inr μ, u => ((dice (S.others (S.preBy b k.1 k.2))).eval F).bind fun p => ((dice (S.fin p μ)).eval F).map fun σ => (σ, u.1 ++ [p], (μ, σ) :: u.2)
  let st (u : List S.Presig × List (Bits × S.Signature)) : ℕ × S.PreState := (u.1.length, ⟨u.1, (List.range u.1.length).reverse, u.2.map (·.1)⟩)
  rw [show ((0, {}) : ℕ × S.PreState) = st ([], []) from rfl, ← run_map st mid, eval_sim, show ([] : List (Bits × S.Signature)) = Prod.snd ([], []) from rfl,
    ← run_map Prod.snd mid, PMF.bind_map, PMF.bind_map, PMF.bind_map]
  · refine congrArg _ (funext fun o => congrArg (PMF.bind ((dice (S.check k.1 o.1.1 o.1.2)).eval F)) (funext fun v => congrArg _ ?_))
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.and_eq_true, @decide_eq_true_iff _ (_)]; simp [st, and_comm]
  · rintro (q | μ) u
    · simp [mid, Scheme.signer, Comp.eval, PMF.pure_map]
    · simp [mid, Scheme.signer, scheme, dice_bind, eval_bind, Comp.eval, PMF.map_bind, PMF.map_comp, PMF.map, Function.comp_def]
  · rintro (q | μ) u
    · simp [mid, viaPre, dice, Comp.sim, Scheme.preOracles, Comp.eval, Comp.bind, pure, PMF.pure_map]
    · simp only [viaPre, dice, Comp.sim, dice_bind (fns S _), sim_bind]
      have fns := fun (p : Prog S.All S.Signature) s => sim_fns S k.1 k.2 p s
      generalize (fun q s => dice (S.preOracles k.1 k.2 q s)) = h at fns ⊢
      simp only [fns]
      simp only [mid, dice, Scheme.preOracles, bind, pure, dice_bind, eval_bind, Comp.eval, PMF.pure_bind, PMF.bind_bind, PMF.map_bind, st]
      refine congrArg _ (funext fun p => ?_)
      obtain ⟨ι, R, hι, hR⟩ := eval_row S F p.1 p.2.1 μ
      have e1 : (u.1 ++ [p])[u.1.length]? = some p := by simp
      have e2 : (List.range u.1.length).reverse.contains u.1.length = false := by simp
      simp only [e1, e2, Scheme.fin, Scheme.challenge, bind, pure, dice_bind, eval_bind, hι, hR, dice, Comp.eval, PMF.pure_bind, PMF.bind_bind,
        Option.getD_some, PMF.map_bind]
      simp [PMF.map, List.range_succ, Function.comp_def]

/-- The standard game as a program of the note. -/
noncomputable def eufProg (A : S.PK → Prog (Signing S) (Bits × S.Signature)) : Prog S.All Bool :=
  (S.others S.gen).bind fun k => ((A k.1).simulate (S := Signing S) (fun
    | .inl q, l => .query q fun r => .pure (r, l)
    | .inr μ, l => ((S.others (S.preBy b k.1 k.2)).bind fun p => S.fin p μ).bind fun σ => .pure (σ, (μ, σ) :: l)) []).bind fun o =>
      (S.check k.1 o.1.1 o.1.2).bind fun v => .pure (decide (o.1.1 ∉ o.2.map Prod.fst) && v)

theorem dice_eufProg (A) : dice (eufProg S b A) = (scheme S b).euf fun pk => dice (A pk) := by
  simp only [eufProg, Scheme.euf, Scheme.forge, dice_bind, dice_sim, dice]
  congr; funext k; congr
  · funext q l; rcases q with q | μ
    · rfl
    · exact dice_bind ..
  · funext o; congr; funext v; congr!

/-- The same under the random oracle. -/
theorem pre_rom (o : S.Others) (A) : (S.probROM o (S.preGame (toPre S b A)) : ℝ) =
    wins S (((scheme S b).subst (fix S o)).euf fun pk => (dice (A pk)).subst (withSigner _ _ (fix S o))) := by
  have e (F) : S.probWith F (S.preGame (toPre S b A)) = S.probWith F (eufProg S b A) := by
    rw [← Rat.cast_inj (α := ℝ), probWith_eq, probWith_eq, pre_eval, dice_eufProg]
  have le (p q : Prog S.All Bool) (h : ∀ F, S.probWith F p = S.probWith F q) : S.probROM o p ≤ S.probROM o q := by
    have := Transfer.transfer (f := o) [(1, p), (-1, q)] (ε := 0) fun F => by simp [lsum, h]
    simpa [lsum] using this
  rw [le_antisymm (le _ _ e) (le _ _ fun F => (e F).symm), probROM_eq, dice_eufProg, Scheme.euf, Scheme.forge_subst]; rfl

/-- The weight that counts calls of the hashes. -/
def hashCalls : (Signing S).Q → ℕ := Sum.elim (fun q => q.isHash.toNat) fun _ => 0

/-- Each signing query costs one presignature and `d + c` calls of the hashes. -/
theorem toPre_bounded (A) (q qs : ℕ) (hA : ∀ pk, (dice (A pk)).Cost (hashCalls S) q ∧ (dice (A pk)).Cost signs qs) :
    S.Bounded (toPre S b A) (q + (S.d + S.c) * qs) qs := fun pk => by
  have hash (pub a μ z) : (dice ((S.inp pub a).bind fun ι => (S.row ι μ).bind fun R => S.others (S.enc pub a μ R z))).Cost
      (fun q => q.isHash.toNat) (S.d + S.c) := by
    have chain (l v) : (dice (S.chain pub a l v)).Cost (fun q => q.isHash.toNat) l.length := by
      induction l generalizing v with
      | nil => exact .pure _ _
      | cons j l ih => exact cost_query.2 ⟨Nat.le_add_left .., fun _ => ih _⟩
    have asks (ι) (l : List (Fin S.c)) : (dice (Prog.mapList (β := BitVec S.h) (fun c => Prog.ask (S := S.All) (.last ι μ c)) l)).Cost
        (fun q => q.isHash.toNat) l.length := by
      induction l with
      | nil => exact .pure _ _
      | cons j l ih => exact cost_query.2 ⟨Nat.le_add_left .., fun r => (dice_bind _ fun bs => Prog.pure (r :: bs)).symm ▸ cost_bind ih (m := 0) fun _ => .pure _ _⟩
    simp only [Scheme.inp, Scheme.row, Scheme.others, bind, pure, dice_bind, bind_assoc, dice_lift, dice, Comp.bind]
    refine cost_bind (by simpa using chain (List.finRange S.d) _) fun _ => cost_bind (m := 0) (by simpa using asks _ (List.finRange S.c)) fun _ => ?_
    refine cost_subst (w := fun _ => 0) (fun _ => ?_) (cost_zero _)
    exact cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩
  simp only [dice_cost, toPre, dice_bind, dice_sim]
  have tail (w : Scheme.PreQ S → Bool) (n) (pub a μ z j) (h : (dice ((S.inp pub a).bind fun ι => (S.row ι μ).bind fun R => S.others (S.enc pub a μ R z))).Cost
      (fun q => (w (.fn q)).toNat) n) : (dice ((fns S ((S.inp pub a).bind fun ι => (S.row ι μ).bind fun R => S.others (S.enc pub a μ R z))).bind
        fun σ => .pure (σ, j + 1))).Cost (fun q => (w q).toNat) n := by
    rw [dice_bind, fns, dice_lift]
    exact cost_bind (m := 0) (cost_subst (fun _ => cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩) h) fun _ => .pure _ _
  refine ⟨cost_bind (m := 0) (cost_sim _ ?_ (hA pk).1 (hA pk).2 _) fun _ => .pure _ _, cost_bind (m := 0) ?_ fun _ => .pure _ _⟩
  · rintro (x | μ) j
    · exact cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩
    · exact cost_query.2 ⟨zero_le, fun _ => cost_query.2 ⟨zero_le, fun _ => tail _ _ _ _ _ _ _ (by simpa [hashCalls, signs, Scheme.PreQ.isHash] using hash _ _ _ _)⟩⟩
  · refine (show qs + 0 * qs = qs by simp) ▸ cost_sim 0 (v := signs) ?_ (hA pk).2 (hA pk).2 0
    rintro (x | μ) j
    · exact cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩
    · exact cost_query.2 ⟨le_rfl, fun _ => cost_query.2 ⟨zero_le, fun _ => tail _ _ _ _ _ _ _ (cost_zero _)⟩⟩

/-- Theorem 2(b) of the note for the standard game, with `q + (d + c) qs` calls of the hashes, if the owner samples presignatures as the box does. -/
theorem euf_bound (o sim p) (h : S.preOwner = S.pre) (hp : S.Unpredictable o sim p) (A) (q qs : ℕ)
    (hA : ∀ pk, (dice (A pk)).Cost (hashCalls S) q ∧ (dice (A pk)).Cost signs qs) : let B := toPre S b A
    wins S (((scheme S b).subst (fix S o)).euf fun pk => (dice (A pk)).subst (withSigner _ _ (fix S o))) ≤
      (S.probROM o (S.nmaGame (S.nmaForger sim B)) + S.advZk o sim qs (S.distinguisher sim B) + S.guessTerm (q + (S.d + S.c) * qs) qs p : ℚ) := by
  intro B; rw [← pre_rom, Rat.cast_le]
  exact Single.preFromKeyOnly S o sim p h hp _ _ _ (toPre_bounded S b A q qs hA)

/-- The same without that condition, with the note's term for sessions of both kinds. -/
theorem euf_bound_kinds (o sim p) (hp : S.Unpredictable o sim p) (A) (q qs : ℕ)
    (hA : ∀ pk, (dice (A pk)).Cost (hashCalls S) q ∧ (dice (A pk)).Cost signs qs) : let B := toPre S b A
    wins S (((scheme S b).subst (fix S o)).euf fun pk => (dice (A pk)).subst (withSigner _ _ (fix S o))) ≤
      (S.probROM o (S.nmaGame (S.nmaForger sim B)) + S.advAsk o S.preBy sim qs (S.asker sim B) + S.guessTerm (q + (S.d + S.c) * qs) qs p : ℚ) := by
  intro B; rw [← pre_rom, Rat.cast_le]
  exact Single.preFromKeyOnlyKinds S o sim p hp _ _ _ (toPre_bounded S b A q qs hA)

/-- Calls of the other functions, a cipher for example: those of the forger, and one run of `enc` for each signing query. -/
theorem toPre_calls (P : S.O.Q → Bool) (e : ℕ) (he : ∀ pub a μ R z, (S.enc pub a μ R z).AtMost P e) (A) (qc qs : ℕ)
    (hA : ∀ pk, (dice (A pk)).Cost (Sum.elim (fun q => (Scheme.Query.otherIn P q).toNat) fun _ => 0) qc ∧ (dice (A pk)).Cost signs qs) (pk) :
    (toPre S b A pk).AtMost (Scheme.PreQ.calls (Scheme.Query.otherIn P)) (qc + e * qs) := by
  have enc (pub a μ z) : (dice ((S.inp pub a).bind fun ι => (S.row ι μ).bind fun R => S.others (S.enc pub a μ R z))).Cost
      (fun q => (Scheme.Query.otherIn P q).toNat) (0 + (0 + e)) := by
    have chain (l v) : (dice (S.chain pub a l v)).Cost (fun q => (Scheme.Query.otherIn P q).toNat) 0 := by
      induction l generalizing v with
      | nil => exact .pure _ _
      | cons j l ih => exact cost_query.2 ⟨le_rfl, fun _ => ih _⟩
    have asks (ι) (l : List (Fin S.c)) : (dice (Prog.mapList (β := BitVec S.h) (fun c => Prog.ask (S := S.All) (.last ι μ c)) l)).Cost
        (fun q => (Scheme.Query.otherIn P q).toNat) 0 := by
      induction l with
      | nil => exact .pure _ _
      | cons j l ih => exact cost_query.2 ⟨le_rfl, fun r => (dice_bind _ fun bs => Prog.pure (r :: bs)).symm ▸ cost_bind ih (m := 0) fun _ => .pure _ _⟩
    simp only [Scheme.inp, Scheme.row, Scheme.others, bind, pure, dice_bind, bind_assoc, dice_lift, dice, Comp.bind]
    refine cost_bind (chain _ _) fun _ => cost_bind (asks _ _) fun _ => cost_subst (fun _ => ?_) ((dice_cost ..).1 (he ..))
    exact cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩
  simp only [dice_cost, toPre, dice_bind, dice_sim]
  refine cost_bind (m := 0) (cost_sim _ ?_ (hA pk).1 (hA pk).2 _) fun _ => .pure _ _
  rintro (x | μ) j
  · exact cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩
  · refine cost_query.2 ⟨zero_le, fun _ => cost_query.2 ⟨zero_le, fun _ => ?_⟩⟩
    rw [dice_bind, fns, dice_lift]
    exact cost_bind (m := 0) (cost_subst (fun _ => cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩)
      (by simpa [signs, Scheme.PreQ.calls] using enc _ _ _ _)) fun _ => .pure _ _

end Games.N000008
