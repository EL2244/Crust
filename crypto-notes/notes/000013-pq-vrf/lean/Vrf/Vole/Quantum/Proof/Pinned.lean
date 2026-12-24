import Vrf.Vole.Statement.Pinned
import Vrf.Vole.Quantum.Proof.Trace
import Vrf.Math.Tables
import Vrf.Nizk.Proof.Basic
/-! # A pinned value, and the game of Vrf.Nizk -/
noncomputable section
namespace Vrf.Vole
open Classical Common Qrom Select
open scoped ENNReal
variable {Q X Key : Type} {R : Q → Type} {S : Core.Verifier Q R} (P : Pin S X Key) [Inhabited X]

/-- The last step of the reduction. -/
def Pin.pick (l : List S.Claim) : Prog Q R X := l.foldr (fun c w => do
  let y ← P.parse c; if (← P.check y.1) = true ∧ P.untrue y.1 then pure y.1 else w) (pure default)
theorem Pin.pick_plain (l) : NoDraw (P.pick l) := by
  induction l with
  | nil => trivial
  | cons c l ih => exact noDraw_bind (P.plain.1 c) fun y => noDraw_bind (P.plain.2.1 _) fun _ => noDraw_ite trivial ih
theorem Pin.pick_val (g) {l c} (hc : c ∈ l) (u : val g (P.check (val g (P.parse c)).1) = true ∧ P.untrue (val g (P.parse c)).1) :
    val g (P.check (val g (P.pick l))) = true ∧ P.untrue (val g (P.pick l)) := by
  induction l with
  | nil => cases hc
  | cons c' l ih =>
    simp only [Pin.pick, List.foldr_cons, val_bind, val_ite, val_pure]
    split_ifs with e
    · exact e
    · exact ih ((List.mem_cons.1 hc).resolve_left fun k => e (k ▸ u))
theorem Pin.pick_calls {o n₁ n₂} (h₁ : ∀ c, Law.Calls o (P.parse c) n₁) (h₂ : ∀ x, Law.Calls o (P.check x) n₂) (l) :
    Law.Calls o (P.pick l) (l.length * (n₁ + n₂)) := by
  induction l with
  | nil => trivial
  | cons c l ih =>
    refine lawCalls_mono (lawCalls_bind (h₁ c) fun y => lawCalls_bind (b := l.length * (n₁ + n₂)) (h₂ _) fun b => ?_)
      (by simp only [List.length_cons]; exact le_of_eq (by ring))
    split_ifs <;> [trivial; exact ih]
theorem fixed_any {α} (g : Table R) (l : List α) {f : α → Prog Q R Prop} (h : ∀ c, NoDraw (f c)) :
    fixed g (Core.anyOf l f) = .pure (∃ c ∈ l, val g (f c)) := Math.fixed_anyOf g f _ l fun c _ => fixed_eq_val g (h c)
theorem counted_leaves {α β a o j q d h n} {p : Prog Q R α} {f : α → Prog Q R β} {L : α → Prop} (c : Counted a o j q d h p)
    (hl : Leaves L p) (hf : ∀ y, L y → Law.Calls o (f y) n) [Inhabited β] : Counted a o j q d (h + n) (p >>= f) := by
  refine (c.bind (f := fun y => if L y then f y else pure default) fun y => by split_ifs with e <;> [exact hf y e; trivial]).same (.of_eq ?_)
  clear c
  induction p with
  | ret y => exact (if_pos hl).symm
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b (hl b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (hl b))

theorem pinned : Pinned := by
  intro Q X Key R S P _
  refine ⟨fun {_} => ⟨fun k x => noDraw_bind (noDraw_all (P.plain.2.2.1 k)) fun _ =>
    noDraw_bind (noDraw_all fun s => P.plain.2.2.2 s k x) fun _ => trivial, fun g k => ⟨noDraw_map _ (noDraw_all (P.plain.2.2.1 k)),
      fun x s u => ?_, fun s s' ne a b => ?_⟩⟩, fun A => ⟨fun E T two ok fits st => ?_, fun a o j q d h n n₁ n₂ c sh h₁ h₂ => ?_⟩⟩
  · have one : ∃! s, val g (P.opens k s) := ⟨s, (u s).2 rfl, fun s' => (u s').1⟩
    simp only [Pin.star, val_bind, val_all, val_pure, dif_pos one, (u _).1 one.choose_spec.1]
  · simp only [Pin.twice, val_map, val_all]; exact ⟨s, s', ne, a, b⟩
  · refine (Math.Steady.pr_le_add st le_rfl fun g => ?_).trans_eq (add_zero _)
    have e : P.liar A = A () >>= P.pick := rfl
    simp only [e, fixed_bind, ← mean_ind_true, Common.mean_bind, ENNReal.ofReal_zero, add_zero, ← mean_add]
    refine mean_mono _ fun l _ => ?_
    rw [fixed_any g l fun c => noDraw_bind (ok g c).1 fun _ => noDraw_bind (T.plain ..) fun _ => noDraw_pure _, fixed_any g l fun c => (fits g c.1).1,
      fixed_eq_val g (P.pick_plain l)]
    simp only [Common.mean_pure, fixed_eq_val g (P.plain.2.1 _), Math.fixed_pure, val_bind, val_pure]
    refine (ind_mono ?_).trans (ind_or_le _ _)
    rintro ⟨c, hc, some', ne⟩
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 some'
    obtain ⟨rfl, chk⟩ := (ok g c).2.1 v hv
    by_cases un : P.untrue (val g (P.parse c)).1
    · exact .inl (P.pick_val g hc ⟨chk, un⟩)
    · obtain ⟨s, os, vs⟩ := (ok g c).2.2 un
      refine .inr ⟨c, hc, by_contra fun k => ne ?_⟩
      rw [hv, (fits g c.1).2.1 c.2.1 s fun s' => ⟨fun u => by_contra fun d => k ((fits g c.1).2.2 s' s d u os), fun u => u ▸ os⟩, vs]
  · exact counted_leaves c sh fun l hl => lawCalls_mono (P.pick_calls h₁ h₂ l) (Nat.mul_le_mul_right _ hl)

variable {Z G α β : Type} {V : Z → Type} {RG : G → Type}
open Quantum in
/-- Counted.via, where the calls that are never made in superposition may go to such calls below. -/
theorem counted_via {a o j q d h} {p : Prog Q R α} (c : Qrom.Counted a o j q d h p) {f : (x : Q) → Prog G RG (R x)} {a' o' k}
    (hc : ∀ x, Law.Calls o' (f x) (if o x then k else 0)) (hf : ∀ x, a x → Reads a' o' (f x) (if o x then k else 0)) :
    Qrom.Counted a' o' (j * k) q d (k * h) (p.via f) := by
  obtain ⟨B, m, e⟩ := c
  have caps {t : Tree B.S Q R α} {q d h} (ht : t.Caps o (Reads a o · j) q d h) :
      (t.serve (fun x (s : Unit) => (·, s) <$> f x) (fun y _ => .ret y) ()).Caps o' (Reads a' o' · (j * k)) q d (k * h) := by
    induction t generalizing q d h with
    | ret b => trivial
    | draw p g ih => exact fun b hb => ih b (ht b hb)
    | ask x g ih =>
      have h1 := ht.1
      have e : (if o x then k else 0) + k * (h - (o x).toNat) = k * h := by
        cases hx : o x <;> simp only [hx] at h1 ⊢
        · simp
        · obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' h1
          simp [Nat.mul_add, Nat.add_comm]
      exact caps_after.2 (Law.spends_map.2 (Law.spends_of_calls (hc x) (by omega) fun r m hm =>
        (ih r (ht.2 r)).mono (fun _ u => u) le_rfl le_rfl (by omega)))
    | act m op g ih => exact ⟨ht.1, fun i => ih i (ht.2 i)⟩
    | layer l g t ih =>
      exact ⟨fun x => (Reads.served (fun x s u => ⟨f x, hf x u, rfl⟩) (ht.1 x)).2 (), ht.2.1, ht.2.2.1, ih ht.2.2.2⟩
  refine counted_tree m.1 (caps (m.2 ())) (.trans (Prog.Same.via e f) (same_of_alike ?_))
  refine .trans ?_ (shadow_serve _ (m.2 ()) (fun g _ => stays_unit g) _ _)
  rw [serve_still, Law.map_bind]
  exact (congrArg (Alike _) (bind_ret _)).mpr (.refl _)
/-- The two families of calls, swapped. -/
def swap : (c : G ⊕ Z) → Prog (Z ⊕ G) (Two V RG) (Two RG V c)
  | .inl x => .ask (.inr x) .ret
  | .inr z => .ask (.inl z) .ret
theorem law_swap (E : Env G RG) (E₀ : Env Z V) (p : Prog (G ⊕ Z) (Two RG V) α) :
    (Core.beside E E₀).law p = (Core.beside E₀ E).law (p.via swap) := by
  have one (s t) : (lawWith (Core.beside E E₀).answer p (s, t)).map Prod.fst =
      (lawWith (Core.beside E₀ E).answer (p.via swap) (t, s)).map Prod.fst := by
    induction p generalizing s t with
    | ret a => simp only [lawWith, Prog.via, PMF.pure_map]
    | draw p k ih => simp only [lawWith, Prog.via, PMF.map_bind, ih]
    | ask x k ih =>
      cases x <;> simp only [lawWith, Prog.via, swap, Prog.bind, Core.beside, PMF.map_bind, PMF.bind_map] <;>
        exact congrArg _ (funext fun r => ih ..)
  simp only [Env.law, Core.beside, PMF.bind_bind, PMF.bind_map] at one ⊢
  rw [PMF.bind_comm]
  exact congrArg _ (funext fun t => congrArg _ (funext fun s => one s t))
theorem own_swap (p : Prog Z V α) : (Nizk.own (RG := RG) p).via swap = Core.left p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (Sum.inl x)) (funext ih)
theorem pr_bind_mono (E : Env Q R) (p : Prog Q R α) {f f' : α → Prog Q R Prop}
    (h : ∀ x s, mean (lawWith E.answer (f x) s) (fun r => ind r.1) ≤ mean (lawWith E.answer (f' x) s) fun r => ind r.1) :
    E.Pr (p >>= f) ≤ E.Pr (p >>= f') := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [← mean_ind_true, Env.law, Common.mean_bind, Common.mean_map, bind_eq, lawWith_bind]
  exact mean_mono _ fun _ _ => mean_mono _ fun r _ => h ..
theorem pinnedBy : PinnedBy := by
  intro Z G Key V RG S R O E₀ ε D b E a U P _ T two A q d h n n₁ n₂ H tab st ok fits chk un pl sh h₁ h₂
  obtain ⟨main, count⟩ := (pinned _ _ Key _ U P).2 A
  have m : (Sum.isLeft : Z ⊕ G → Bool) = Sum.elim Qrom.all fun _ => false := funext fun x => by cases x <;> rfl
  refine (main _ T two ok fits st).trans (add_le_add_left (le_trans ?_ (H G RG E a (P.liar A) q d _ tab
    (count _ _ 1 q d h n n₁ n₂ pl sh (m ▸ h₁) fun x => chk x ▸ calls_left (h₂ ..)))) _)
  refine pr_bind_mono _ _ fun x s => ?_
  simp only [chk, bind_eq, lawWith_bind, Common.mean_bind]
  exact mean_mono _ fun r _ => by simpa [lawWith, pure] using ind_mono fun k => ⟨k.1, un x k.2⟩
theorem toSystem : ToSystem := by
  intro Z St W K V S R O F U once t ε D b G RG E a B q d h dooms tab c
  have main (E₀) (H : O.QSound E₀ D b) : (O.system F U once t).sound (Core.beside E E₀) B ≤ b q d h := by
    have pl := (counted_via c (f := swap) (a' := Sum.elim Qrom.all a) (o' := Sum.elim Qrom.all fun _ => false) (k := 1)
      (fun | .inl _ | .inr _ => ⟨le_rfl, fun _ => trivial⟩) fun | .inl _, u | .inr _, u => ⟨u, le_rfl, fun _ => trivial⟩).map
      fun x => (U.st x.1, x.2)
    rw [one_mul, one_mul] at pl
    refine le_trans ?_ (H G RG E a _ q d h tab pl)
    rw [Nizk.System.sound, Env.Pr, law_swap, via_bind, Ops.cheats, cheats, bind_map_left]
    refine pr_bind_mono _ _ fun x s => ?_
    simp only [via_bind, own_swap, Ops.system]
    split_ifs with e
    · simp only [bind_eq, lawWith_bind, Common.mean_bind]
      exact mean_mono _ fun r _ => by
        simpa [lawWith, Prog.via, pure] using ind_mono fun k => ⟨k.1, dooms _ (by simpa using k.2) _ _ e⟩
    · exact (le_of_eq (by simp [lawWith, Prog.via, pure, Core.left, bind_eq, Prog.bind])).trans zero_le
  exact ⟨main, fun ν H => by
    have := main _ H
    rwa [Nizk.System.sound, Env.Pr, Math.law_beside, ← Nizk.rom_law] at this⟩
end Vrf.Vole
