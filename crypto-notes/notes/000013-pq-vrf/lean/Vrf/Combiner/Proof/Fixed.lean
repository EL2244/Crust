import Vrf.Core.Proof.Tied
import Vrf.Core.Proof.Logs
import Vrf.Core.Proof.Lifts
import Common.Ladder.Proof.LowPart
import Vrf.Combiner.Statement
/-! # Laws at fixed hash functions, runs that are ordered step by step, and logs of guessing games -/
noncomputable section
namespace Vrf.Combiner
open Classical Vrf.Core Vrf.Core.Proof
open Common hiding right
open scoped ENNReal
variable {Z Z' Q α β γ σ τ : Type} {V : Z → Type} {V' : Z' → Type} {R : Q → Type} (g : (z : Z) → V z)

@[simp] theorem fx_pure (a : α) : fixed g (pure a) = .pure a := rfl
@[simp] theorem fx_bind (p : Prog Z V α) (f : α → Prog Z V β) : fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z k ih => exact ih _
@[simp] theorem fx_map (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f := fx_bind g p _
@[simp] theorem fx_sample (l : PMF α) : fixed g (sample l) = l := PMF.bind_pure l
@[simp] theorem fx_call (z : Z) : fixed g (call z) = .pure (g z) := rfl
@[simp] theorem fx_left (g : (z : Z ⊕ Z') → Two V V' z) (p : Prog Z V α) : fixed g (left p) = fixed (fun z => g (.inl z)) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask z k ih => exact ih _
@[simp] theorem fx_right (g : (z : Z ⊕ Z') → Two V V' z) (p : Prog Z' V' α) : fixed g (right p) = fixed (fun z => g (.inr z)) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask z k ih => exact ih _
theorem fx_each {n : ℕ} (f : Fin n → Prog Z V α) : fixed g (each n f) = each n fun i => fixed g (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, fx_bind, ih, fx_pure]; rfl
/-- A program served by a host that passes its calls on. -/
theorem serve_via_pass {X : Type} {W : X → Type} (p : Prog Z V α) (j : (z : Z) → Prog X W (V z)) (h : (x : X) → σ → Prog Q R (W x × σ))
    (k : (z : Z) → Prog Q R (V z)) (s : σ) (e : ∀ z, (j z).serve h s = (·, s) <$> k z) : (p.via j).serve h s = (·, s) <$> p.via k := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l f ih => simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih => simp only [via_bind, via_call, serve_seq, e, bind_map_left, _root_.map_bind, ih]

/-- Tests that are ordered on related values have ordered means. -/
def Le (Rel : α → β → Prop) (p : PMF α) (p' : PMF β) : Prop :=
  ∀ (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞), (∀ a b, Rel a b → F a ≤ F' b) → mean p F ≤ mean p' F'
namespace Le
variable {Rel : α → β → Prop} {p : PMF α} {p' : PMF β}
theorem pure {a b} (r : Rel a b) : Le Rel (.pure a) (.pure b) := fun F F' h => by simpa using h a b r
theorem draw (q : PMF γ) {f : γ → PMF α} {f' : γ → PMF β} (h : ∀ c ∈ q.support, Le Rel (f c) (f' c)) : Le Rel (q.bind f) (q.bind f') :=
  fun F F' e => by rw [mean_bind, mean_bind]; exact mean_mono _ fun c hc => h c hc F F' e
theorem bind {δ : Type} {f : α → PMF γ} {f' : β → PMF δ} {Rel₂ : γ → δ → Prop} (c : Le Rel p p') (c₂ : ∀ a b, Rel a b → Le Rel₂ (f a) (f' b)) :
    Le Rel₂ (p.bind f) (p'.bind f') := fun F F' e => by rw [mean_bind, mean_bind]; exact c _ _ fun a b r => c₂ a b r F F' e
theorem serve {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} {Rel : σ → τ → Prop}
    (step : ∀ x s t, Rel s t → Le (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (fixed g (h x s)) (fixed g (h' x t))) (p : Prog Q R α) {s t}
    (r : Rel s t) : Le (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (fixed g (p.serve h s)) (fixed g (p.serve h' t)) := by
  induction p using Prog.induction_do generalizing s t with
  | hp a => exact pure ⟨rfl, r⟩
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, fx_bind, fx_sample]; exact draw l fun b _ => ih b r
  | hc x k ih =>
    simp only [serve_seq, serve_call, fx_bind]
    exact (step x s t r).bind fun ⟨a, s⟩ ⟨b, t⟩ ⟨e, r⟩ => by cases e; exact ih a r
theorem each {n : ℕ} {Rel : Fin n → α → β → Prop} {p : Fin n → PMF α} {p' : Fin n → PMF β} (h : ∀ i, Le (Rel i) (p i) (p' i)) :
    Le (fun a b => ∀ i, Rel i (a i) (b i)) (each n p) (each n p') := by
  induction n with
  | zero => exact pure fun i => i.elim0
  | succ n ih => exact (h 0).bind fun a b r => (ih fun i => h i.succ).bind fun v w r' => pure (Fin.cases r r')
theorem imp {p p' : PMF Prop} (t : Le (· → ·) p p') : p True ≤ p' True := by
  rw [← mean_ind_true, ← mean_ind_true]; exact t _ _ fun _ _ => ind_mono
end Le
/-- The value of `anyOf` on tests that draw nothing. -/
theorem fx_anyOf (l : List α) {f : α → Prog Z V Prop} {P : α → Prop} (h : ∀ a, fixed g (f a) = .pure (P a)) :
    fixed g (anyOf l f) = .pure (∃ a ∈ l, P a) := by
  induction l with
  | nil => exact congrArg PMF.pure (by simp)
  | cons a l ih => show fixed g (f a >>= fun u => anyOf l f >>= fun w => Pure.pure (u ∨ w)) = _; simp [h, ih, PMF.pure_map]

theorem serve_left {Q α : Type} {R : Q → Type} (S : System Q R) (p : Prog Q R α) (s) : (left p).serve S.host s = (·, s) <$> p := by
  rw [left, serve_via_pass p _ _ call _ fun _ => rfl, via_self]
theorem serve_right {Q : Type} {R : Q → Type} (S : System Q R) (c s) : (right (call (R := S.Reply) c)).serve S.host s = S.host (.inr c) s := serve_call ..

/-! ## Logs of guessing games -/
section
open System Function
variable {Q : Type} {R : Q → Type} {S : Scheme Q R} {n : ℕ}
abbrev G (S : Scheme Q R) (n : ℕ) := (S.system (S.lasting n (asked := true))).guessing
/-- The entries that were proved or asked for. -/
def used (l : (G S n).Log) (e : Fin n × S.In) : Prop := (∃ a r, ⟨.act (.inl (.prove e.1 e.2 a)), r⟩ ∈ l) ∨ ∃ r, ⟨.output e, r⟩ ∈ l
def Calm (l : (G S n).Log) : Prop := ∀ i r, ⟨.act (.inl (.corrupt i)), r⟩ ∈ l → r = none
theorem fresh_iff {l : (G S n).Log} (c : Calm l) (e) : Fresh l e ↔ ¬ used l e := by
  rw [Fresh, used, not_or, not_exists (p := fun r => _ ∈ l)]
  refine and_congr_left fun _ => not_congr ⟨fun ⟨l', s, o⟩ => ?_, fun ⟨a, r, m⟩ => ⟨_, List.suffix_rfl, .inr ⟨_, a, ?_, .inl rfl⟩⟩⟩
  · have back : ∀ a b, (a, b) ∈ l'.filterMap (fun a => a.1.getLeft?.map (·, a.2)) → ∃ r, ⟨.act (.inl a), r⟩ ∈ l ∧ b = (G S n).done (.inl a) r := fun a b m => by
      obtain ⟨⟨_ | _, _⟩, m', e⟩ := List.mem_filterMap.1 m <;> cases e
      obtain ⟨⟨_ | _ | _, r⟩, m'', e⟩ := List.mem_filterMap.1 (s.subset m') <;> cases e
      exact ⟨r, m'', rfl⟩
    rcases o with ⟨l'', s', -⟩ | ⟨x, a, h, rfl | f⟩
    · obtain ⟨r, m, e⟩ := back _ _ (s'.subset (.head _)); rw [c _ r m] at e; cases e
    · obtain ⟨r, m, -⟩ := back _ _ h; exact ⟨a, r, m⟩
    · exact f.elim
  · exact List.mem_filterMap.2 ⟨(.inl (.prove e.1 e.2 a), true), List.mem_filterMap.2 ⟨_, m, by simp⟩, rfl⟩
/-- A guess in time at a value that `val` confirms. -/
def Won (val : Fin n × S.In → Option S.Out) : (G S n).Log → Prop
  | [] => False
  | ⟨.act (.inr g), _⟩ :: l => (¬ used l g.1 ∧ val g.1 = some g.2) ∨ Won val l
  | _ :: l => Won val l
theorem fx_foretells (g) (s : (G S n).State) (val) (h : ∀ e, fixed g ((G S n).output s.1 e s.2.1) = .pure (val e)) (c : Calm s.2.2) :
    fixed g (foretells _ () s) = .pure (Won val s.2.2) := by
  obtain ⟨k, σ, l⟩ := s
  let W : (G S n).Log → Prop := fun | ⟨.act (.inr g), _⟩ :: l => Fresh l g.1 ∧ val g.1 = some g.2 | _ => False
  rw [foretells, fx_anyOf g _ (P := W) fun t => by
    rcases t with _ | ⟨⟨_ | (_ | g) | _, _⟩, _⟩ <;> first | rfl | simp only [fx_map, h, PMF.pure_map, W]]
  congr 1; dsimp only at *; clear h
  induction l with
  | nil => simp [W, Won]
  | cons a l ih =>
    have c' : Calm l := fun i r m => c i r (.tail _ m)
    rw [List.tails_cons, List.exists_mem_cons_iff, ih c']
    rcases a with ⟨_ | (_ | g) | _, _⟩ <;> simp [W, Won, fresh_iff c']
theorem used_cons {l : (G S n).Log} {c e} : used (c :: l) e ↔ ((∃ a, c.1 = .act (.inl (.prove e.1 e.2 a))) ∨ c.1 = .output e) ∨ used l e := by
  obtain ⟨c, r⟩ := c
  refine ⟨fun h => h.elim (fun ⟨a, r, m⟩ => (List.mem_cons.1 m).elim (fun q => .inl (.inl ⟨a, by cases q; rfl⟩)) fun m => .inr (.inl ⟨a, r, m⟩))
    fun ⟨r, m⟩ => (List.mem_cons.1 m).elim (fun q => .inl (.inr (by cases q; rfl))) fun m => .inr (.inr ⟨r, m⟩), ?_⟩
  rintro ((⟨a, rfl⟩ | rfl) | ⟨a, r, m⟩ | ⟨r, m⟩)
  exacts [.inl ⟨a, r, .head _⟩, .inr ⟨r, .head _⟩, .inl ⟨a, r, .tail _ m⟩, .inr ⟨r, .tail _ m⟩]
theorem first_keeps {K : Type} (σ : Fin n → K × K) (i j) (k : K) : (update σ i ((σ i).1, k) j).1 = (σ j).1 := by
  by_cases e : j = i
  · subst e; simp
  · simp [update_of_ne e]
theorem calm_nil : Calm (S := S) (n := n) [] := fun _ _ m => absurd m List.not_mem_nil
theorem used_output {l : (G S n).Log} {e e' r} : used (⟨.output e', r⟩ :: l) e ↔ e = e' ∨ used l e := used_cons.trans (or_congr_left ⟨fun h => by rcases h with ⟨_, h⟩ | h <;> cases h; rfl, fun h => .inr (by rw [h])⟩)
theorem used_prove {l : (G S n).Log} {e : Fin n × S.In} {i x a r} : used (⟨.act (.inl (.prove i x a)), r⟩ :: l) e ↔ e = (i, x) ∨ used l e :=
  used_cons.trans (or_congr_left ⟨fun h => by rcases h with ⟨_, h⟩ | h <;> cases h; rfl, fun h => .inl ⟨a, by rw [h]⟩⟩)
theorem used_guess {l : (G S n).Log} {e g r} : used (⟨.act (.inr g), r⟩ :: l) e ↔ used l e := used_cons.trans (by simp)
theorem used_corrupt {l : (G S n).Log} {e g r} : used (⟨.act (.inl (.corrupt g)), r⟩ :: l) e ↔ used l e := used_cons.trans (by simp)
theorem Calm.cons {l : (G S n).Log} (h : Calm l) {c} (hc : ∀ i r, c = ⟨.act (.inl (.corrupt i)), r⟩ → r = none) : Calm (c :: l) :=
  fun i r m => (List.mem_cons.1 m).elim (fun q => hc i r q.symm) (h i r)
end
end Vrf.Combiner
