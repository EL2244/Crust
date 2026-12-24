import Vrf.Symmetric.ManyQuantum.Proof.Watch
/-! # Against the simulator, the finder is the predictor in its game -/
noncomputable section
namespace Vrf.Symmetric.Told
open Classical Function Vrf.Math
open Vrf.Core hiding Played
open Vole (Bits Probe Wits Proof proving Plays notedAfter)
open Qrom (Counted Reads Table)
open Common hiding right
open Quantum (Code Tabled Attacker)
open Nizk (World own Asker Ask rom)
open scoped ENNReal
variable {G Z Y α : Type} {RG : G → Type} {V : Z → Type} {D : Told RG V} {m : ℕ}
/-- The simulator tests only statements whose proofs were asked for. -/
structure Mimic.Tidy (X : D.Mimic) (P : D.R.St → Prop) where
  (I : X.σ → Prop) (start : I X.start) (prove : ∀ s l, I l → P s → Leaves (I ·.2) (X.prove s l))
  query : ∀ l z, I l → Law.Calls (fun | .test s _ => decide (¬ P s) | _ => false) (X.query l z) 0
theorem calls_or {Q : Type} {A : Q → Type} {o o' : Q → Bool} {p : Prog Q A α} (h : Law.Calls o p 0) (h' : Law.Calls o' p 0) :
    Law.Calls (fun x => o x || o' x) p 0 := by
  induction p with
  | ret => trivial
  | draw d f ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x f ih =>
    have a := h.1; have b := h'.1
    exact ⟨by simp_all, fun r => Law.calls_mono (ih r (Law.calls_mono (h.2 r) (Nat.sub_le ..)) (Law.calls_mono (h'.2 r) (Nat.sub_le ..))) (Nat.zero_le _)⟩
theorem law_quiet {Q Q' σ : Type} {A : Q → Type} {A' : Q' → Type} (g : Table A') {h : (x : Q) → σ → Prog Q' A' (A x × σ)} {a : Q → Bool} {s}
    (e : ∀ x, a x → h x s = (·, s) <$> Prod.fst <$> h x s) {p : Prog Q A α} (c : Law.Calls (!a ·) p 0) :
    lawWith (fun x s => fixed g (h x s)) p s = (fixed g (p.via fun x => Prod.fst <$> h x s)).map (·, s) := by
  induction p with
  | ret => exact (PMF.pure_map (·, s) _).symm
  | draw d f ih => exact (bind_congr_support _ fun b hb => ih b (c b hb)).trans (PMF.map_bind ..).symm
  | ask x f ih =>
    have : a x := by have := c.1; simpa using this
    rw [lawWith, e x this, fixed_map, PMF.bind_map, Prog.via, ← bind_eq, fixed_seq, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r (Law.calls_mono (c.2 r) (Nat.sub_le ..)))
namespace Named
variable (N : D.Named) (salted : Z → Option D.R.St) [Nonempty D.F.D] [Nonempty D.F.H] [Nonempty D.F.X] {X : D.Mimic} (x : X.Ok) (ok : D.Ok)
  {γ : Table RG} (t₀ t₁ : Table V) {pk : Fin m → D.F.PK} {k : Fin m → D.F.Key} (u : Sound (Math.join γ t₁) pk k)
  (T : X.Tidy fun s => ∃ e, stOf (Math.join γ t₀) pk k e = s)
abbrev simmed (X : D.Mimic) (γ : Table RG) (pk : Fin m → D.F.PK) (k) (c l) := fixed (Math.join γ t₁) ((X.host c l).via (truths γ t₀ pk k).answer)
abbrev owned (γ : Table RG) (c) (s : (D.F.keyed.probedAny m).State) := fixed (Math.join γ t₁) ((D.F.keyed.probedAny m).host c s)
include x T in
omit [Nonempty D.F.D] [Nonempty D.F.H] [Nonempty D.F.X] in
theorem sim_lifts (p : World RG V α) (l) (i : T.I l) : lawWith (simmed t₀ t₁ X γ pk k) (p.via lifts) l =
    (fixed (Math.join γ t₁) (p.via fun c => X.oracle call (fun δ => pure (openedAny k δ)) pk c l)).map (·, l) := by
  induction p with
  | ret => exact (PMF.pure_map (·, l) _).symm
  | draw d f ih => exact (congrArg _ (funext ih)).trans (PMF.map_bind ..).symm
  | ask c f ih =>
    rcases c with c | z
    · exact (PMF.pure_bind ..).trans (ih _)
    have : fixed (Math.join γ t₁) ((X.query l z).via (truths γ t₀ pk k).answer) = fixed _ (X.oracle call (fun δ => pure (openedAny k δ)) pk (.inr z) l) :=
      fixed_via_off (calls_or (reads_off (x.query l z).1) (T.query l z i)) fun
        | .hash _, _ => rfl
        | .test s δ, h => .trans (by rw [Wits.answer, truths, if_pos (by simpa using h)]; rfl) (reply_wits (γ := γ) rfl (.test s δ) nofun)
    refine .trans ?_ (congrArg _ (fixed_seq ..)).symm
    show PMF.bind (fixed _ (Prog.via _ (_ <$> _))) _ = _
    rw [via_map, fixed_map, this, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext ih)
include x ok u T in
theorem back_eq (n) (p : Prog _ (N.Inner m) (List (D.Guess m))) : let g₀ := Math.join γ t₀
    mean (fixed (Math.join γ t₁) ((X.run ((fun r => Wins g₀ pk k n r.1 r.2) <$> p.serve (N.desk g₀ pk k) [])).via (truths γ t₀ pk k).answer)) ind =
      mean (fixed (Math.join γ t₁) ((Prod.fst <$> p.serve (N.back pk X (datas g₀ pk)) X.start).serve (D.F.keyed.probedAny m).host (pk, (k, ()), []) >>=
        fun r => (D.F.keyed.probedAny m).predicts n r.1 r.2)) ind := by
  intro g₀
  let S := D.F.keyed.probedAny m
  rw [Mimic.run, via_map, via_serve, fixed_map, mean_map, Qrom.Normal.fixed_serve, lawWith_map, mean_map, lawWith_serve, mean_map,
    fixed_seq, mean_bind, Qrom.Normal.fixed_serve, lawWith_map, mean_map, lawWith_serve, mean_map]
  have quiet {β} (lg) {q : Prog _ (Two (Two RG V) S.Reply) β} (c : Law.Calls (!S.mark ·) q 0) := law_quiet (Math.join γ t₁) (h := S.host)
    (s := (pk, (k, ()), lg)) (by rintro (c | c | c | c | c) h <;> first | rfl | (cases h; done) | simp only [S, System.host, Functor.map_map]) c
  have hu (lg c) : fixed (Math.join γ t₁) ((left (R' := S.Reply) (call c)).via fun x => Prod.fst <$> S.host x (pk, (k, ()), lg)) =
    .pure (Math.join γ t₁ c) := rfl
  have ht (lg δ) : fixed (Math.join γ t₁) ((right (R := Two RG V) (call (R := S.Reply) (.peek (.inl δ)))).via fun x => Prod.fst <$> S.host x (pk, (k, ()), lg)) =
    .pure (openedAny k δ) := by simp only [openedAny, opened]; exact congrArg PMF.pure (by simp only [Keyed.sees, Option.bind_some])
  have val (e : D.Entry m) : fixed (Math.join γ t₁) ((D.F.keyed.crowd m).value pk k e) = .pure (valueAny g₀ pk k e) := by
    rw [value_apart γ t₀ t₁]; exact D.F.fixed_value ..
  refine Vole.Cipher.mean_rel (fun (τ : List (D.Entry m) × X.σ) (v : X.σ × S.State) => τ.2 = v.1 ∧ T.I v.1 ∧ v.2 = (pk, (k, ()), v.2.2.2) ∧
    ∀ e, e ∈ τ.1 ↔ ∃ r, ⟨.output e, r⟩ ∈ v.2.2.2) ?_ p ⟨rfl, T.start, rfl, by simp⟩ ?_
  · rintro c ⟨L, l⟩ ⟨l', pk', ka, lg⟩ ⟨e₀, i₀, e, i⟩ φ φ' H
    obtain rfl : l = l' := e₀
    rw [e]; dsimp only at i i₀ ⊢; clear e
    simp only [mean_map]
    rcases c with c | e | g
    · simp only [desk, back, lawWith_map, mean_map, sim_lifts x t₀ t₁ T _ _ i₀]
      rw [quiet lg (Nizk.calls_via_zero (fun | .inl _ => ⟨le_rfl, fun _ => trivial⟩ | .inr z => reads_off (x.reads (o := fun _ => false)
        (n := fun _ => false) (u := 0) (v := 0) (fun _ => by exact ⟨rfl, le_rfl, fun _ => trivial⟩) (fun _ => by exact ⟨rfl, le_rfl, fun _ => trivial⟩)
        (fun _ => by exact ⟨rfl, le_rfl, fun _ => trivial⟩) (fun _ _ => calls_none _ fun _ => rfl) _ _ z)) _), via_via, mean_map,
        fixed_via_congr fun c => X.oracle_eq (hu lg) (ht lg) pk c l]
      exact mean_congr _ fun r _ => H _ _ (_, pk, (k, ()), lg) ⟨rfl, i₀, rfl, i⟩
    · have o : lawWith (owned t₁ γ) (right (R := Two RG V) (call (R := S.Reply) (.output e))) (pk, (k, ()), lg) =
          .pure (some (valueAny g₀ pk k e), pk, (k, ()), ⟨.output e, some (valueAny g₀ pk k e)⟩ :: lg) := by
        rw [right, via_call, lawWith_call]; simp only [owned, System.host, fixed_map, val, PMF.pure_map]
      have pr : fixed (Math.join γ t₁) ((X.prove (stOf g₀ pk k e) l).via (truths γ t₀ pk k).answer) =
          fixed (Math.join γ t₁) ((X.prove (stOf g₀ pk k e) l).via (reply call (fun δ => pure (openedAny k δ)) pk)) :=
        fixed_via_off (x.prove _ l) fun
          | .hash _, _ => rfl
          | .said s, h => by
            obtain rfl : s = _ := by simpa using h
            rw [Wits.answer, stOf, st_apart ok t₀ t₁, truths_st ok, witsAny_st (γ := γ) rfl ok u]; rfl
      simp only [desk, back, lawWith_map, lawWith_call, mean_map, simmed, Mimic.host, pr]
      erw [lawWith_seq, o, PMF.pure_bind, lawWith_map, quiet _ (x.calls (n := fun _ => false) (w := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩)
        (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (calls_none _ fun _ => rfl) _), X.proof_eq (hu _) (ht _)]
      simp only [g₀, datas_apart ok γ t₀ t₁, value_apart γ t₀ t₁, stOf, st_apart ok t₀ t₁]
      simp only [Mimic.proof, Option.getD_some, via_self, fixed_seq, fixed_map, mean_map, datas, valueAny, Frame.fixed_claim, PMF.pure_bind]
      refine mean_congr _ fun (r : _ × X.σ) hr => .trans ?_ (H _ (e :: L, r.2) (_, pk, (k, ()), _) ⟨rfl, ?_, rfl, fun e' => ?_⟩)
      · rw [Option.map_map]; rfl
      · exact fixed_leaves _ (Nizk.leaves_via (T.prove _ l i₀ ⟨e, congrArg D.st (st_apart ok ..)⟩) _) r hr
      · simp only [List.mem_cons, i, exists_or]
        exact or_congr_left ⟨fun a => ⟨_, by rw [a]⟩, fun ⟨_, a⟩ => by cases a; rfl⟩
    · have o : lawWith (owned t₁ γ) (right (R := Two RG V) (call (R := S.Reply) (.peek (.inr g)))) (pk, (k, ()), lg) =
          .pure (decide (valueAny g₀ pk k g.1 = g.2), pk, (k, ()), lg) := by
        rw [right, via_call, lawWith_call]; simp only [owned, System.host, fixed_map, val, PMF.pure_map]
      simp only [desk, back, lawWith_map, mean_map]
      erw [o, mean_pure]
      exact (H _ (L, l) (l, pk, (k, ()), lg) ⟨rfl, i₀, rfl, i⟩).trans (mean_pure (_, pk, (k, ()), lg) fun a => φ' (a.1, l, a.2)).symm
  · rintro w ⟨L, l⟩ ⟨l', pk', ka, lg⟩ ⟨-, -, e, i⟩
    dsimp only at i e ⊢
    rw [e, System.predicts, fixed_anyOf _ _ (fun g => g.1 ∉ L ∧ valueAny g₀ pk k g.1 = g.2) _ fun g _ => ?_, mean_pure]
    · rfl
    · simp only [fixed_map, val, PMF.pure_map]
      refine congrArg PMF.pure (propext (and_congr ?_ Option.some_inj))
      simp [Core.System.Fresh, System.Opened, i, S]
end Named
end Vrf.Symmetric.Told
