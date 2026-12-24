import Vrf.Vole.AesHide.Statement.Unveil
import Vrf.Vole.AesHide.Proof.Quantum.Veil
import Vrf.Math.SteadyLaws
/-! # The worlds of finders on tables -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Function
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {P : Params} {G α : Type} {RG : G → Type}

section Pure
variable (g : Qrom.Table (Checked P RG)) (T : P.St → Dg)
def ansAt (b : Bool) (L : List P.St) : (c : Asked P G) → Told P RG c
  | .hash (.inl (.salt s)) => if s ∈ L ∨ (b ∧ g (.inr s) = true) then g (.inl (.hash (.inl (.salt s)))) else T s
  | .prove s u => if g (.inr s) = true then g (.inl (.prove s u)) else none
  | c => g (.inl c)
def nextL (L : List P.St) : Asked P G → List P.St | .prove s _ => if g (.inr s) = true then s :: L else L | _ => L
def sure (b : Bool) (c : Asked P G) (L : List P.St) : PMF (Told P RG c × List P.St) := .pure (ansAt g T b L c, nextL g L c)
/-- The veil over the table g. -/
def shade : (c : Chk P G) → List P.St → PMF (Checked P RG c × List P.St)
  | .inl (.prove s _), L => .pure (g _, s :: L)
  | .inl c, L => .pure (ansAt g T false L c, L)
  | .inr _, L => .pure (g _, L)
theorem shade_guard (c : Asked P G) (L) : lawWith (shade g T) (guard c L) L = .pure ((ansAt g T false L c, nextL g L c), nextL g L c) := by
  cases c with
  | prove s u =>
    simp only [guard, check, pass, ansAt, nextL]
    rw [lawWith_call_seq, shade, PMF.pure_bind]
    split
    · rw [lawWith_map, lawWith_call, shade, PMF.pure_map]
    · rfl
  | _ => simp only [guard, pass]; rw [lawWith_map, lawWith_call]; exact PMF.pure_map ..
theorem shade_guarded (p : Asker RG (V P) P.St Unit (Proof (ops P)) α) (L) :
    (lawWith (shade g T) (p.serve guard L) L).map (·.1.1) = (lawWith (sure g T false) p L).map (·.1) := by
  induction p generalizing L with
  | ret => simp [Prog.serve, lawWith, PMF.pure_map]
  | draw ω k ih => simp only [Prog.serve, lawWith, PMF.map_bind, ih]
  | ask c k ih => rw [Prog.serve, lawWith_bind, shade_guard, PMF.pure_bind, lawWith, sure, PMF.pure_bind]; exact ih ..
def Hits (L : List P.St) (c : Asked P G) : Prop := ∃ s ∈ early L c, g (.inr s) = true
theorem shade_probe (L L') (c : Asked P G) : lawWith (shade g T) (probe L c) L' = .pure (decide (Hits g L c), L') := by
  unfold probe Hits
  cases early L c with
  | none => simp [lawWith]
  | some s => simp only [Option.elim_some, check]; rw [lawWith_call, shade]; simp
theorem ansAt_off {L c} (h : ¬ Hits g L c) : ansAt g T true L c = ansAt g T false L c := by
  rcases c with c | (z | z) | _ <;> try rfl
  cases z <;> try rfl
  next s => by_cases a : s ∈ L <;> simp_all [ansAt, Hits, early]
theorem shade_named [Fintype P.St] (r L') : lawWith (shade g T) (named (RG := RG) r) L' =
    .pure (∃ y ∈ r, ∃ c ∈ y.1, Hits g y.2 c, L') := by
  have : lawWith (shade g T) (all (check (P := P) (RG := RG))) L' = .pure (fun s => g (.inr s), L') := by
    rw [all, lawWith_map, Quantum.lawWith_each (v := fun n => g (.inr ((Fintype.equivFin P.St).symm n))) fun n => (lawWith_call ..).trans rfl, PMF.pure_map]
    exact congrArg (fun x => PMF.pure (x, L')) (funext fun i => congrArg (fun s => g (.inr s)) (Equiv.symm_apply_apply ..))
  rw [named, lawWith_map, this, PMF.pure_map]; rfl
theorem fixed_cloak (b c L) : fixed (Math.join g fun _ => ()) (cloak b c (T, L)) = .pure (ansAt g T b L c, T, nextL g L c) := by
  unfold cloak
  rw [Core.left, Math.fixed_via _ _ g fun _ => rfl]
  rcases c with c | (z | z) | s
  · rfl
  · cases z <;> try rfl
    next s => by_cases a : s ∈ L <;> cases b <;> cases e : g (.inr s) <;> simp [a, e, ansAt, nextL, pass, check, PMF.pure_map]
  · rfl
  · cases e : g (.inr s) <;> simp [e, ansAt, nextL, pass, check, guard, PMF.pure_map]
end Pure
theorem law_aside {Q : Type} {R : Q → Type} (g : Qrom.Table R) (q : Prog (Q ⊕ Empty) (Two R fun _ => Unit) α) :
    fixed g (aside (fun _ => .pure ()) q) = fixed (Math.join g fun _ => ()) q := by
  rw [Math.fixed_aside, Qrom.law_random_pi]
  simp only [Math.fixed_fill]
  exact (congrArg _ (funext fun c => by rw [Subsingleton.elim c fun _ => ()])).trans (PMF.bind_const ..)
theorem fixed_cloaked [Fintype P.St] (g : Qrom.Table (Checked P RG)) (b) (p : Asker RG (V P) P.St Unit (Proof (ops P)) Prop) :
    fixed g ((cloaked b).run (fun _ => p) ()) = (unif (P.St → Dg)).bind fun T => (lawWith (sure g T b) p []).map (·.1) := by
  rw [Layer.run]
  refine (law_aside ..).trans ?_
  refine congrArg _ (funext fun T => ?_)
  show fixed _ (p.serve (cloak b) (T, []) >>= fun r => pure r.1) = _
  simp only [fixed_bind, Late.fixed_serve, Math.fixed_pure]
  generalize ([] : List P.St) = L
  induction p generalizing L with
  | ret => simp [lawWith, PMF.pure_map]
  | draw ω k ih => simp only [lawWith, PMF.map_bind, PMF.bind_bind, ih]
  | ask c k ih => simp only [lawWith, sure, fixed_cloak, PMF.pure_bind]; exact ih ..

variable {wit : Wits (S := P.S) P.R RG} (hw : ∀ s, NoDraw (wit s)) (g₀ : Qrom.Table (Two RG (V P)))
variable (wit) in
def realAt (c : Asked P G) : Told P RG c := val g₀ (proving wit (ops P).prove c)
variable (wit) in
def checkedAt : Qrom.Table (Checked P RG) | .inl c => realAt wit g₀ c | .inr s => (val (fun x => g₀ (.inl x)) (wit s)).isSome
theorem still_other {σ : Type} {h : (c : Asked P G) → σ → PMF (Told P RG c × σ)} {side : Qrom.Table RG}
    (e : ∀ x t, h (.other x) t = .pure (side x, t)) {p : Prog G RG α} (hp : NoDraw p) (t) :
    lawWith h (p.via fun x => call (Ask.other x)) t = .pure (val side p, t) := by
  induction p with
  | ret => rfl
  | draw => exact hp.elim
  | ask x k ih => exact (lawWith_call_seq ..).trans (by rw [e, PMF.pure_bind]; exact ih _ (hp _))
include hw
theorem fixed_proving (p : Asker RG (V P) P.St Unit (Proof (ops P)) α) :
    fixed g₀ (p.via (proving wit (ops P).prove)) = fixed (realAt wit g₀) p :=
  Math.fixed_via _ _ _ (fun c => fixed_eq_val _ (by
    cases c with
    | prove s _ =>
      refine noDraw_bind (noDraw_via (fun _ => noDraw_call _) (hw s)) fun r => ?_
      cases r; exacts [trivial, noDraw_via (fun _ => noDraw_call _) (noDraw_prove _ _)]
    | _ => exact noDraw_call _)) p
theorem fixed_real (B : Finder P RG α) : fixed g₀ ((lower wit B).via (proving wit (ops P).prove)) = fixed (checkedAt wit g₀) B := by
  rw [fixed_proving hw, lower]
  refine Math.fixed_via _ _ _ (fun c => ?_) B
  rcases c with c | s
  · rfl
  · rw [fixed_map, Math.fixed_via _ _ (fun x => g₀ (.inl x)) fun _ => rfl, fixed_eq_val _ (hw s), PMF.pure_map]; rfl
theorem fixed_veiled [Fintype P.St] (B : Finder P RG α) : fixed g₀ ((veiled (lower wit B)).via (proving wit (ops P).prove)) =
    (unif (P.St → Dg)).bind fun T => (lawWith (shade (checkedAt wit g₀) T) B []).map (·.1) := by
  rw [fixed_proving hw]
  simp only [veiled, fixed_bind, fixed_map, Math.fixed_sample, Late.fixed_serve, lower, lawWith_via]
  refine congrArg _ (funext fun T => congrArg _ (congrArg (lawWith · B []) (funext₂ fun c L => ?_)))
  rcases c with c | s
  · rw [lawWith_call]
    rcases c with c | (z | z) | s <;> try rfl
    cases z <;> try rfl
    next s => by_cases a : s ∈ L <;> simp [veilHost, veil, shade, ansAt, a, PMF.pure_map, checkedAt]
  · rw [lawWith_map, still_other (side := fun x => g₀ (.inl x)) (fun _ _ => rfl) (hw s), PMF.pure_map]; rfl
theorem fixed_served [Fintype (Pt P)] (ν) (B : Finder P RG α) :
    fixed g₀ ((simulate ν (lower wit B)).via (replies wit)) = fixed g₀ ((served ν B).via (replies wit)) := by
  have left (s) : NoDraw (Core.left (wit s) : World RG (V P) _) := noDraw_via (fun _ => noDraw_call _) (hw s)
  have e (q : Sim P RG α) : fixed g₀ (q.via (replies wit)) = fixed (fun c => val g₀ (replies wit c)) q :=
    Math.fixed_via _ _ _ (fun c => fixed_eq_val _ (by
      rcases c with (c | c | c | c) | c; exacts [noDraw_call _, noDraw_call _, noDraw_map _ (left _), noDraw_map _ (left _), noDraw_map _ (left _)])) q
  simp only [e, simulate, served, fixed_map, Late.fixed_serve, lower, lawWith_via]
  refine congrArg _ (congrArg (lawWith · B []) (funext₂ fun c l => ?_))
  rcases c with c | s
  · exact lawWith_call ..
  · rw [lawWith_map, still_other (side := fun x => g₀ (.inl x)) (fun _ _ => rfl) (hw s), PMF.pure_map]
    simp only [fixed_map, Math.fx_call, PMF.pure_map, replies, Wits.answer, val_map, Option.isSome_map, Core.left, val_via]
    rfl
omit hw

variable [Fintype (Pt P)] {E : Env G RG}
/-- The ideal oracles, drawn by the program. -/
def selfDrawn (p : World RG (V P) α) : Prog G RG α :=
  sample (μ P) >>= fun ω => p.via fun | .inl x => call x | .inr z => pure (tab ω z)
theorem pr_tabled (p : World RG (V P) Prop) : (Core.beside E (ideal P)).Pr p = E.Pr (selfDrawn p) := by
  rw [Env.Pr, Env.Pr, ← mean_ind_true, ← mean_ind_true, bridge, Env.mean_law, mean_comm]
  refine congrArg _ (mean_congr _ fun e _ => ?_)
  rw [selfDrawn, lawWith_sample_seq, mean_bind]
  refine mean_congr _ fun ω _ => ?_
  rw [lawWith_via]
  congr 2; funext c e; rcases c with x | z
  · exact (lawWith_call ..).symm
  · rfl
theorem fixed_tabled (side : Qrom.Table RG) (p : World RG (V P) α) :
    fixed side (selfDrawn p) = (μ P).bind fun ω => fixed (Math.join side (tab ω)) p := by
  rw [selfDrawn, fixed_bind, Math.fixed_sample]
  exact congrArg _ (funext fun ω => Math.fixed_via _ _ _ (fun c => by cases c <;> rfl) p)
theorem steady_world (hE : Math.Steady E) : Math.Steady (Core.beside E (ideal P)) := fun ι _ p a c h => by
  simp only [pr_tabled]
  refine hE ι _ a c fun side => le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_)
    (Math.steady_table (μ P) (fun ω => Math.join side (tab ω)) ι p a c h)
  rw [Math.fixed_pr, fixed_tabled, Env.Pr, Math.law_table]
/-- Statements with no witness may stay veiled. -/
theorem plain_eq [Fintype P.St] (hE : Math.Steady E) (hw : ∀ s, NoDraw (wit s)) (p : Asker RG (V P) P.St Unit (Proof (ops P)) Prop) :
    (Core.beside E (ideal P)).Pr (p.via (proving wit (ops P).prove)) =
      (Core.beside E (ideal P)).Pr ((lower wit ((cloaked true).run (fun _ => p) ())).via (proving wit (ops P).prove)) := by
  rw [pr_tabled, pr_tabled]
  refine hE.eq fun side => ext_mean fun φ => ?_
  simp only [fixed_tabled, fixed_real hw, fixed_proving hw, fixed_cloaked, mean_bind]
  let no (s : P.St) : Prop := ¬ (val side (wit s)).isSome
  have inv : Involutive fun x : Ω P × (P.St → Dg) => (salts no x.2 x.1, fun s => if no s then x.1.1 (.salt s) else x.2 s) := fun x =>
    Prod.ext (Prod.ext (funext fun z => by cases z <;> simp +contextual [salts]) rfl) (funext fun s => by
      by_cases a : no s <;> simp [salts, a])
  refine .trans (mean_congr _ fun ω _ => (mean_const (unif (P.St → Dg)) _).symm) (.trans (mean_invol _ inv fun x =>
    mean (fixed (realAt wit (Math.join side (tab x.1))) p) φ).symm (mean_congr _ fun ω _ => mean_congr _ fun T _ => ?_))
  set g := checkedAt wit (Math.join side (tab ω))
  have ans (L : List P.St) (hL : ∀ s ∈ L, ¬ no s) (c) : ansAt g T true L c = realAt wit (Math.join side (tab (salts no T ω))) c := by
    rcases c with c | (z | z | z) | s <;> try rfl
    · cases z <;> try rfl
      next s =>
        have : (s ∈ L ∨ true = true ∧ g (.inr s) = true) ↔ ¬ no s := ⟨fun h => h.elim (hL s) fun h => not_not.2 h.2, fun h => .inr ⟨rfl, not_not.1 h⟩⟩
        refine (if_congr this rfl rfl).trans ?_
        show _ = (salts no T ω).1 (.salt s)
        by_cases a : no s
        · rw [if_neg (not_not.2 a)]; exact (if_pos a).symm
        · rw [if_pos a]; exact (if_neg a).symm
    · simp only [ansAt, g, checkedAt, realAt, proving, val_bind, val_side]
      show (if (val side (wit s)).isSome = true then _ else _) = _
      rcases e : val side (wit s) with _ | x
      · rfl
      obtain ⟨f, ef, h⟩ := prove_salt s x.1
      have o (u : Ω P) : val (Math.join side (tab u)) (own ((ops P).prove (s, x.2) x.1) : World RG (V P) _) =
          val (tab u) (f (u.1 (.salt s))) := (val_via ..).trans ((congrArg _ ef).trans (val_bind ..))
      have same : (salts no T ω).1 (.salt s) = ω.1 (.salt s) := by simp [salts, no, e]
      simp only [Option.isSome_some, if_true, Option.elim_some, o, same]
      refine ((trace_congr (tab ω) (g' := tab (salts no T ω)) _ fun y hy => ?_).1).symm
      have := unmarked_trace _ (h _) y hy
      obtain ⟨z | z | z, v⟩ := y
      · cases z <;> first | rfl | cases this
      all_goals rfl
  refine congrArg (mean · φ) ?_
  have hL : ∀ s ∈ ([] : List P.St), ¬ no s := nofun
  generalize ([] : List P.St) = L at hL
  induction p generalizing L with
  | ret => simp [lawWith, PMF.pure_map]
  | draw ω k ih => simp only [lawWith, fixed, PMF.map_bind]; exact congrArg _ (funext fun b => ih b L hL)
  | ask c k ih =>
    simp only [lawWith, sure, PMF.pure_bind, ans L hL]
    refine ih _ _ fun s hs => ?_
    cases c <;> try exact hL s hs
    simp only [nextL] at hs
    split at hs
    · next e => exact (List.mem_cons.1 hs).elim (fun a => a ▸ not_not.2 e) (hL s)
    · exact hL s hs
end Vrf.Vole.Cipher
