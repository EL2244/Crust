import Vrf.Symmetric.Ideal.Proof.Relay
import Vrf.Core.Proof.Tables
import Vrf.Vole.Proof.Val
/-! # The two games of keyed calls are the real game and a game with no key -/
noncomputable section
namespace Vrf.Symmetric.Ideal
open Quantum (Tabled)
open Classical Common Vrf.Core Qrom Function Vole
open scoped ENNReal
variable {Z G K α β Q Q' Ω : Type} {V : Z → Type} {RG : G → Type} {R : Q → Type} {R' : Q' → Type}

def drop (t : (y : Q') → R' y) : (c : Q ⊕ Q') → Prog Q R (Two R R' c) | .inl x => call x | .inr y => pure (t y)
def join (g : (x : Q) → R x) (t : (y : Q') → R' y) : (c : Q ⊕ Q') → Two R R' c | .inl x => g x | .inr y => t y
theorem law_table (E : Env Q R) (ω : PMF Ω) (tab : Ω → (y : Q') → R' y) (p : Prog (Q ⊕ Q') (Two R R') α) :
    (beside E (table ω tab)).law p = E.law (sample ω >>= fun w => p.via (drop (tab w))) := by
  rw [← Proof.law_inline, Proof.inline, Env.law_sample_seq, Env.law_sample_seq]
  refine congrArg _ (funext fun w => ?_)
  have key (H : (x : Q ⊕ Q') → Ω → Prog Q R (Two R R' x × Ω)) (h₁ : ∀ x t, H (.inl x) t = (·, t) <$> call x)
      (h₂ : ∀ x t, H (.inr x) t = sample (.pure (tab t x, t))) (s) :
      lawWith E.answer (Prod.fst <$> p.serve H w) s = lawWith E.answer (p.via (drop (tab w))) s := by
    induction p generalizing s with
    | ret a => rfl
    | draw d k ih => exact congrArg d.bind (funext fun b => ih b s)
    | ask x k ih =>
      rcases x with x | x
      · simp only [Prog.serve]; erw [h₁]; exact congrArg (E.answer x s).bind (funext fun r => ih r.1 r.2)
      · simp only [Prog.serve]; erw [h₂]; exact (PMF.pure_bind (tab w x, w) _).trans (ih _ s)
  exact congrArg E.start.bind (funext fun s => congrArg _ (key _ (fun _ _ => rfl) (fun _ _ => rfl) s))
theorem fixed_drop (g : (x : Q) → R x) (t : (y : Q') → R' y) (p : Prog (Q ⊕ Q') (Two R R') α) :
    fixed g (p.via (drop t)) = fixed (join g t) p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext ih)
  | ask x k ih => rcases x with x | x <;> exact ih _
theorem mean_fixed (g : (x : Q) → R x) (p : Prog Q R α) (f : α → Prog Q R β) (φ : β → ℝ≥0∞) :
    mean (fixed g (p >>= f)) φ = mean (fixed g p) fun a => mean (fixed g (f a)) φ := by rw [fixed_bind, mean_bind]
theorem mean_fixed_sample (g : (x : Q) → R x) (p : PMF α) (f : α → Prog Q R β) (φ : β → ℝ≥0∞) :
    mean (fixed g (sample p >>= f)) φ = mean p fun a => mean (fixed g (f a)) φ := mean_bind _ _ _
theorem mean_fixed_map (g : (x : Q) → R x) (p : Prog Q R α) (f : α → β) (φ : β → ℝ≥0∞) :
    mean (fixed g (f <$> p)) φ = mean (fixed g p) fun a => φ (f a) := by rw [fixed_map, mean_map]

variable (M : Mode V RG K) {Act Peek : Type} {Ans : Act → Type} {Seen : Peek → Type}
theorem mean_shift (φ : Equiv.Perm M.X → ℝ≥0∞) (y : M.X) :
    mean (unif (Unit → Equiv.Perm M.X)) (fun P => φ (shift M (P ()) y)) = mean (unif _) φ :=
  mean_unif_congr ((Equiv.funUnique Unit _).trans (Equiv.mulLeft (Equiv.subRight y))) φ
theorem mean_coin (g : (x : Q) → R x) (φ : M.X → ℝ≥0∞) : mean (fixed g (coin M)) φ = mean (unif _) φ := by
  rw [← mean_unif_congr (Equiv.funUnique (Fin 1) M.X) φ]
  exact (mean_bind _ _ _).trans (congrArg _ (funext fun _ => mean_pure _ _))
theorem mean_target {T : M.R → M.X} (hT : Bijective T) (a : M.X) (φ : M.R → Equiv.Perm M.X → ℝ≥0∞) :
    mean (unif _) (fun r => mean (unif (Unit → Equiv.Perm M.X)) fun P => φ r (shift M (P ()) (P () a - T r))) =
      mean (unif _) fun P => φ ((Equiv.ofBijective T hT).symm (P a)) P := by
  let ψ (P : Equiv.Perm M.X) := φ ((Equiv.ofBijective T hT).symm (P a)) P
  have e (P : Unit → Equiv.Perm M.X) : mean (unif _) (fun r => φ r (shift M (P ()) (P () a - T r))) =
      mean (unif _) fun y => ψ (shift M (P ()) y) := by
    rw [← mean_unif_congr ((Equiv.ofBijective T hT).trans (Equiv.subLeft (P () a)))]
    refine congrArg _ (funext fun r => ?_)
    simp [ψ, shift]
  rw [mean_comm]; simp only [e]; rw [mean_comm]; simp only [mean_shift M ψ, mean_const]; rfl

variable (ans : (a : Act) → Ans a) (see : Option M.Key → (p : Peek) → Seen p)
abbrev Log (Ans : Act → Type) (Seen : Peek → Type) := List ((c : Ask M Act Peek) × Asks.Reply M.X Ans Seen c)
/-- The host of the real game. -/
def honest : (c : M.Call ⊕ Ask M Act Peek) → (M.S × M.R) × M.Key × Log M Ans Seen →
    Prog M.Call M.Ans (Rep M Ans Seen c × (M.S × M.R) × M.Key × Log M Ans Seen)
  | .inl x, s => (·, s) <$> call x
  | .inr (.output e), s => (fun r => (r, s.1, s.2.1, ⟨.output e, r⟩ :: s.2.2)) <$> some <$> M.keyed.value s.1 s.2.1 e
  | .inr (.act a), s => pure (ans a, s.1, s.2.1, ⟨.act a, ans a⟩ :: s.2.2)
  | .inr (.peek p), s => pure (see (some s.2.1) p, s)
theorem cached (g P pk k) (p : Prog _ (Rep M Ans Seen) α) (φ : α → Log M Ans Seen → ℝ≥0∞) (s : St M Ans Seen)
    (hs : ∀ e ∈ s.1, e.2.2 = P (val g (M.hash (M.inputAt pk e.1)) + M.inn k) + M.out k) :
    mean (fixed (join g (both P)) (p.serve (honest M ans see) (pk, k, s.2))) (fun r => φ r.1 r.2.2.2) =
      mean (fixed g (p.serve (below M ans (M.inputAt pk) see P (some k)) s)) fun r => φ r.1 r.2.2 := by
  induction p generalizing s with
  | ret a => exact (mean_pure _ _).trans (mean_pure (a, s) fun r => φ r.1 r.2.2).symm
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

variable (B : M.S × M.R → Prog _ (Rep M Ans Seen) α)
/-- A uniform public key, and the game of keyed calls. -/
abbrev End (α : Type) (Ans : Act → Type) (Seen : Peek → Type) :=
  ((α × M.X × St M Ans Seen) × M.X × (M.Key → M.X) × M.X) × M.Key × Keyed.Log (One M) M.Key
abbrev Idle (α : Type) (Ans : Act → Type) (Seen : Peek → Type) := (α × St M Ans Seen) × M.X × (M.Key → M.X)
def whole (b : Bool) (W : M.S × M.R → End M α Ans Seen → Prop) : Prog (Z ⊕ G) (Two V RG) Prop :=
  sample (unif _) >>= fun pk => W pk <$> Keyed.game (unif M.Key) see b (player M ans pk (B pk))
def real (W : α → M.Key → Log M Ans Seen → Prop) : Prog M.Call M.Ans Prop :=
  M.keyed.keygen >>= fun y => (fun r => W r.1 r.2.2.1 r.2.2.2) <$> (B y.1).serve (honest M ans see) (y.1, y.2, [])
theorem honest_key (g) (p : Prog _ (Rep M Ans Seen) α) (s) : ∀ r ∈ (fixed g (p.serve (honest M ans see) s)).support, r.2.2.1 = s.2.1 := by
  induction p generalizing s with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]
  | draw d f ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b s r hb
  | ask x f ih => rcases x with (z | x) | x | a | x <;> exact ih _ _
variable {M} {ν : (z : Z) → PMF (V z)} {E : Env G RG}
theorem tabled (hE : Whole E) : Tabled (beside (.random ν) E) fun _ => true :=
  Proof.whole_tabled (Proof.whole_beside (Proof.whole_random ν) hE) _
theorem real_eq (ok : M.Ok ν) (hE : Whole E) (W) : (M.world ν E).Pr (real M ans see B W) =
    (beside (.random ν) E).Pr (whole M ans see B true fun _ r => W r.1.1.1 r.2.1 r.1.1.2.2.2) := by
  rw [Env.Pr, Mode.world, idealPerm, law_table]
  refine Proof.pr_eq (tabled hE) fun g => ?_
  simp only [← mean_ind_true, whole, game_eq, mean_fixed_sample, mean_fixed_map, fixed_drop, real, LawfulMonad.bind_assoc,
    bind_map_left, if_true, pure_bind]
  rw [mean_unif_prod, mean_comm]
  refine congrArg _ (funext fun s => ?_)
  rw [mean_comm, mean_comm (unif M.R)]
  refine congrArg _ (funext fun k => ?_)
  have nd (z) : NoDraw (M.hash z) := noDraw_map _ (noDraw_call _)
  simp only [fixed_bind_val g (nd _), fixed_bind_val g (ok.plain _).1, mean_fixed_map]
  rw [mean_target M (ok.onto g s k) _ fun r P =>
    mean (fixed g ((B (s, r)).serve (below M ans (M.inputAt (s, r)) see P (some k)) ([], []))) fun x => ind (W x.1 k x.2.2)]
  refine congrArg _ (funext fun P => ?_)
  have := ok.commits g P s k _ ((Equiv.ofBijective _ (ok.onto g s k)).apply_symm_apply _)
  rw [mean_fixed, (congrArg (fixed · _) (funext fun c => by cases c <;> rfl)).trans this, mean_pure, mean_fixed_map,
    ← cached M ans see g P _ k _ (fun a l => ind (W a k l)) ([], []) (by simp)]
  exact mean_congr _ fun r hr => by rw [honest_key M ans see _ _ _ r hr]
variable (M)
/-- The game with no key. -/
def idle (pk : M.S × M.R) : Prog (Z ⊕ G) (Two V RG) ((α × St M Ans Seen) × M.X × (M.Key → M.X)) := do
  let c ← M.hash (M.seedAt pk.1); let t ← M.target pk; let P ← sample (unif (Equiv.Perm M.X))
  (·, c, t) <$> (B pk).serve (below M ans (M.inputAt pk) see P none) ([], [])
def keyless (W : M.S × M.R → M.Key → Idle M α Ans Seen → Prop) : Prog (Z ⊕ G) (Two V RG) Prop :=
  sample (unif _) >>= fun pk => sample (unif M.Key) >>= fun k => W pk k <$> idle M ans see B pk
theorem fixed_whole (g) (W) (W' : M.S × M.R → M.Key → (α × St M Ans Seen) × M.X × (M.Key → M.X) → Prop)
    (h : ∀ pk k c t y (r : α × St M Ans Seen), W pk (((r.1, y, r.2), c, t, y), k, first M (c, t, y) :: r.2.1.map (logged M y)) →
      W' pk k (r, c, t)) : fixed g (whole M ans see B false W) True ≤ fixed g (keyless M ans see B W') True := by
  simp only [← mean_ind_true, whole, keyless, idle, game_eq, mean_fixed, mean_fixed_map, Bool.false_eq_true, if_false, mean_coin,
    show ∀ (β : Type) (p : PMF β), fixed g (sample p) = p from fun _ _ => PMF.bind_pure _]
  refine mean_mono _ fun pk _ => mean_mono _ fun k _ => ?_
  rw [mean_comm]
  refine mean_mono _ fun c _ => ?_
  rw [mean_comm]
  refine mean_mono _ fun t _ => ?_
  rw [mean_comm]
  refine mean_le _ fun y _ => ?_
  rw [← mean_shift M _ y]
  exact mean_mono _ fun P _ => mean_mono _ fun r _ => ind_mono (h pk k c t y r)
theorem fixed_keyless (g) (W : α → M.Key → Log M Ans Seen → Prop) :
    fixed g (whole M ans see B false fun _ r => W r.1.1.1 r.2.1 r.1.1.2.2.2) True =
      fixed g (keyless M ans see B fun _ k r => W r.1.1 k r.1.2.2) True := by
  simp only [← mean_ind_true, whole, keyless, idle, game_eq, mean_fixed, mean_fixed_map, Bool.false_eq_true, if_false, mean_coin,
    show ∀ (β : Type) (p : PMF β), fixed g (sample p) = p from fun _ _ => PMF.bind_pure _, mean_const]
  refine congrArg _ (funext fun pk => congrArg _ (funext fun k => ?_))
  rw [mean_comm]
  exact (congrArg _ (funext fun y => mean_shift M (fun P => mean (fixed g ((B pk).serve (below M ans (M.inputAt pk) see P none) ([], [])))
    fun r => ind (W r.1 k r.2.2)) y)).trans (mean_const _ _)
end Vrf.Symmetric.Ideal
