import Vrf.Symmetric.ManyIdeal.Proof.Relay
import Vrf.Math.Tables
/-! # The two games of keyed calls are the real game and a game with no keys -/
noncomputable section
namespace Vrf.Symmetric.Ideal.Many
open Classical Common Vrf.Core Qrom Function Vole
open scoped ENNReal
variable {Z G K α β γ : Type} {V : Z → Type} {RG : G → Type} {M : Mode V RG K} {m : ℕ}
variable {Act Peek : Type} {Ans : Act → Type} {Seen : Peek → Type} (ans : (a : Act) → Ans a)
  (see : Option (Sec M m) → (p : Peek) → Seen p) (e : M.R ≃ M.X)

theorem each_map (p : PMF α) (f : Fin m → α → β) : (each m fun i => p.map (f i)) = (each m fun _ => p).map fun v i => f i (v i) := by
  induction m with
  | zero => exact (congrArg PMF.pure (Subsingleton.elim _ _)).trans (PMF.pure_map ..).symm
  | succ m ih =>
    simp only [each_succ, ih]
    show (p.map _).bind (fun a => (PMF.map ..).bind fun w => .pure _) = (p.bind fun a => PMF.bind _ fun w => .pure _).map _
    simp only [PMF.bind_map, PMF.map_bind, PMF.pure_map, comp_def]
    congr; funext a; congr; funext w; congr; funext i; cases i using Fin.cases <;> rfl
/-- Independent uniform pairs are a pair of uniform vectors. -/
theorem mean_pairs [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] (φ : (Fin m → α × β) → ℝ≥0∞) :
    mean (unif _) φ = mean (unif (Fin m → α)) fun a => mean (unif (Fin m → β)) fun b => φ fun i => (a i, b i) := by
  rw [← mean_unif_congr (Equiv.arrowProdEquivProdArrow _ _ _).symm, mean_unif_prod]; rfl
/-- The host of the real game. -/
def honest : (c : M.Call ⊕ Ask (pool M m) Act Peek) → Pks M m × Sec M m × Log (pool M m) Ans Seen →
    Prog M.Call M.Ans (Rep (pool M m) Ans Seen c × Pks M m × Sec M m × Log (pool M m) Ans Seen)
  | .inl x, s => (·, s) <$> call x
  | .inr (.output x), s => (fun r => (r, s.1, s.2.1, ⟨.output x, r⟩ :: s.2.2)) <$> some <$> (M.keyed.crowd m).value s.1 s.2.1 x
  | .inr (.act a), s => pure (ans a, s.1, s.2.1, ⟨.act a, ans a⟩ :: s.2.2)
  | .inr (.peek p), s => pure (see (some s.2.1) p, s)
theorem cached (g P pk k) (p : Prog _ (Rep (pool M m) Ans Seen) α) (φ : α → Sec M m → Log (pool M m) Ans Seen → ℝ≥0∞)
    (s : St (pool M m) Ans Seen) (hs : ∀ x ∈ s.1, x.2.2 = P (val g (M.hash (pts pk x.1)) + M.inn (k x.1.1)) + M.out (k x.1.1)) :
    mean (fixed (join g (both P)) (p.serve (honest ans see) (pk, k, s.2))) (fun r => φ r.1 r.2.2.1 r.2.2.2) =
      mean (fixed g (p.serve (below ans see pk P (some k)) s)) fun r => φ r.1 k r.2.2 := by
  induction p generalizing s with
  | ret a => exact (mean_pure _ _).trans (mean_pure (a, s) fun r => φ r.1 k r.2.2).symm
  | draw d f ih => exact (mean_bind _ _ _).trans ((congrArg _ (funext fun b => ih b s hs)).trans (mean_bind _ _ _).symm)
  | ask x f ih =>
    rcases x with (z | x) | x | a | x
    iterate 2 exact ih _ s hs
    · simp only [Prog.serve, below, owner]
      split
      · rename_i e he
        have e1 : e.1 = x := by simpa using List.find?_some he
        have e2 := hs e (List.mem_of_find?_eq_some he)
        rw [e1] at e2
        have := ih (some e.2.2) (s.1, ⟨.output x, some e.2.2⟩ :: s.2) hs
        rw [e2] at this ⊢
        exact this
      · exact ih _ (s.1 ++ [(x, _, _)], _) fun e he => (List.mem_append.1 he).elim (hs e) fun h => by
          rw [List.mem_singleton.1 h]; rfl
    · exact ih _ (s.1, _) hs
    · exact ih _ s hs

variable (B : Pks M m → Prog _ (Rep (pool M m) Ans Seen) α)
abbrev End (M : Mode V RG K) (m : ℕ) (α : Type) (Ans : Act → Type) (Seen : Peek → Type) :=
  ((α × St (pool M m) Ans Seen) × Pre M m × (Fin m → M.X)) × Sec M m × Keyed.Log (One M) (Sec M m)
def whole (b : Bool) (W : End M m α Ans Seen → Prop) : Prog (Z ⊕ G) (Two V RG) Prop :=
  sample (unif _) >>= fun s => W <$> Keyed.game (unif _) see b (player ans e B s)
def real (W : α → Sec M m → Log (pool M m) Ans Seen → Prop) : Prog M.Call M.Ans Prop :=
  (M.keyed.crowd m).keygen >>= fun y => (fun r => W r.1 r.2.2.1 r.2.2.2) <$> (B y.1).serve (honest ans see) (y.1, y.2, [])
variable {ν : (z : Z) → PMF (V z)} {E : Env G RG}
/-- What pre reads on a table. -/
def seen (g : Table (Two V RG)) (s : Fin m → M.S) : Pre M m :=
  (fun i => val g (M.hash (M.seedAt (s i))), fun i r => val g (M.target (s i, r)))
theorem fixed_pre (ok : M.Ok ν) (g) (s : Fin m → M.S) (f : Pre M m → Prog _ (Two V RG) β) : fixed g (pre s >>= f) = fixed g (f (seen g s)) := by
  rw [fixed_bind_val g (p := pre s) (Vole.noDraw_bind (Vole.noDraw_each fun _ => noDraw_map _ (noDraw_call _)) fun _ =>
    Vole.noDraw_bind (Vole.noDraw_each fun _ => noDraw_all fun _ => (ok.plain _).1) fun _ => trivial)]
  simp only [pre, val_bind, val_each, val_all, val_pure, seen]
theorem real_eq (ok : M.Ok ν) (hE : Whole E) (W) : (M.world ν E).Pr (real ans see B W) =
    (beside (.random ν) E).Pr (whole ans see e B true fun r => W r.1.1.1 r.2.1 r.1.1.2.2) := by
  rw [Env.Pr, Mode.world, idealPerm, law_table]
  refine Proof.pr_eq (tabled hE) fun g => ?_
  let str (P : Equiv.Perm M.X) (y : M.S × M.Key) :=
    (Equiv.ofBijective _ (ok.onto g y.1 y.2)).symm (P (val g (M.hash (M.seedAt y.1)) + M.inn y.2))
  have key (P) : fixed (join g (both P)) M.keyed.keygen = (unif (M.S × M.Key)).map fun y => ((y.1, str P y), y.2) := by
    have c (s k) : fixed (join g (both P)) (M.commit s k) = .pure (str P (s, k)) :=
      (congrArg (fixed · _) (funext fun c => by cases c <;> rfl)).trans
        (ok.commits g P s k _ ((Equiv.ofBijective _ (ok.onto g s k)).apply_symm_apply _))
    ext y
    simp only [← mean_ind_eq, mean_fixed_sample, mean_fixed_map, c, mean_pure, mean_map, mean_unif_prod]
  simp only [← mean_ind_true, whole, game_eq, mean_fixed_sample, mean_fixed_map, fixed_drop, real, bind_map_left, if_true, pure_bind,
    _root_.map_bind, fixed_pre ok, Functor.map_map]
  simp only [mean_fixed, mean_fixed_map, Math.fixed_each, key, each_map, mean_map, ← unif_pi, mean_pairs]
  rw [mean_comm]
  refine congrArg _ (funext fun s => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun k => ?_)
  rw [← mean_unif_congr (Equiv.funUnique Unit _)]
  refine congrArg _ (funext fun P => ?_)
  have : named e s (fun i => twist e ((seen g s).2 i) (k i) (P () ((seen g s).1 i + M.inn (k i)))) = fun i => (s i, str (P ()) (s i, k i)) :=
    funext fun i => by
      rw [named, twist_eq e (T := (seen g s).2 i) (ok.onto g (s i) (k i))]; exact congrArg _ (e.symm_apply_apply _)
  rw [this]
  exact cached ans see g (P ()) _ k _ (fun a k l => ind (W a k l)) ([], []) (by simp)
/-- The game with no keys. -/
def idle (pk : Pks M m) : Prog (Z ⊕ G) (Two V RG) ((α × St (pool M m) Ans Seen) × Pre M m) := do
  let y ← pre fun i => (pk i).1; let P ← sample (unif (Equiv.Perm M.X))
  (·, y) <$> (B pk).serve (below ans see pk P none) ([], [])
def keyless (W : Pks M m → Sec M m → (α × St (pool M m) Ans Seen) × Pre M m → Prop) : Prog (Z ⊕ G) (Two V RG) Prop :=
  sample (unif _) >>= fun pk => sample (unif _) >>= fun k => W pk k <$> idle ans see B pk
theorem fixed_whole (ok : M.Ok ν) (g) (W) : fixed g (whole ans see e B false W) True = fixed g (keyless ans see B fun pk k r =>
    W ((r.1, r.2, fun i => e (pk i).2), k, firsts e r.2 (fun i => e (pk i).2) ++ r.1.2.1.map logged)) True := by
  simp only [← mean_ind_true, whole, keyless, idle, game_eq, mean_fixed_sample, mean_fixed_map, Bool.false_eq_true, if_false,
    _root_.map_bind, fixed_pre ok, Functor.map_map, mean_pairs]
  refine congrArg _ (funext fun s => ?_)
  rw [mean_comm (unif (Fin m → M.R))]
  refine congrArg _ (funext fun k => ?_)
  rw [mean_comm, ← mean_unif_congr (Equiv.piCongrRight fun _ : Fin m => e)]
  refine congrArg _ (funext fun r => ?_)
  rw [← mean_unif_congr (Equiv.funUnique Unit (Equiv.Perm M.X))]
  have : named e s (Equiv.piCongrRight (fun _ => e) r) = fun i => (s i, r i) := funext fun i => by simp [named]
  rw [this]; rfl
end Vrf.Symmetric.Ideal.Many
