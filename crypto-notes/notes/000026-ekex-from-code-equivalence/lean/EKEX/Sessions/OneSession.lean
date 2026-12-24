import EKEX.Sessions.Settled
import EKEX.Sessions.Strategies

/-! # One session among many

Fix all other sessions. If this one stops or aborts, it makes no difference whether its key is real. Otherwise its key comes
from the first accepted batch, which is an exact one. Fixing the other seven as well leaves a `Setting`. -/

noncomputable section
namespace EKEX
open Complexity Function
set_option synthInstance.maxSize 2000

/-- Independent trials succeed except with probability `f`. If `φ` vanishes without a success, and the first success
contributes at most `e` whatever the other trials are, then the mean of `φ` is at most `e` times the mean number of trials. -/
theorem ex_first_success {β : Type} (μ : Law β) (A : β → Prop) [DecidablePred A] {e f : ℝ} (he : 0 ≤ e)
    (fails : (μ.pr fun b => ¬A b) ≤ f) (hf : f < 1) : ∀ (k : ℕ) (φ : (Fin k → β) → ℝ),
    (∀ B, (∀ l, ¬A (B l)) → φ B = 0) →
    (∀ B l, (∀ l' < l, ¬A (B l')) → (μ.ex fun b => if A b then φ (update B l b) else 0) ≤ e) →
      (μ.iid (Fin k)).ex φ ≤ e / (1 - f) := by
  have pos : 0 < 1 - f := by linarith
  intro k
  induction k with
  | zero => exact fun φ none _ => Law.ex_le_const _ fun B => (none B fun l => l.elim0).trans_le (by positivity)
  | succ k ih =>
    intro φ none first
    have now : (μ.ex fun b => (μ.iid (Fin k)).ex fun B => if A b then φ (Fin.cons b B) else 0) ≤ e := by
      rw [Law.ex_comm]
      refine Law.ex_le_const _ fun B => ?_
      simpa only [Fin.update_cons_zero] using first (Fin.cons μ.nonempty.some B) 0 (by simp)
    have later (b : β) (hb : ¬A b) : ((μ.iid (Fin k)).ex fun B => φ (Fin.cons b B)) ≤ e / (1 - f) := by
      refine ih _ (fun B h => none _ (Fin.cases hb h)) fun B l h => ?_
      simpa only [Fin.cons_update] using first (Fin.cons b B) l.succ
        (Fin.cases (fun _ => hb) fun l' lt => h l' (Fin.succ_lt_succ_iff.1 lt))
    rw [Law.iid, Law.pi_finCons, Law.ex_bind]
    calc _ ≤ μ.ex fun b => ((μ.iid (Fin k)).ex fun B => if A b then φ (Fin.cons b B) else 0) +
            if ¬A b then e / (1 - f) else 0 :=
          Law.ex_mono _ fun b => by
            by_cases hb : A b
            · simp [hb]
            · simpa [hb] using later b hb
      _ ≤ e + f * (e / (1 - f)) := by rw [Law.ex_add, Law.ex_ite, mul_zero, add_zero]; gcongr
      _ = _ := by field_simp; ring

theorem isProj_some {α β : Type} [Bits α] [Bits β] {f : α → β} (h : IsProj f) : IsProj fun x => some (f x)
  | .inl _ => const_mem_inputs 1
  | .inr j => h j

namespace Implementation
variable {P : Protocol} (I : Implementation P) {n : ℕ}

def transcriptOf (v : Fin 8 → Fate) (salt : Fin 8 → Salt) (sent : Fin 8 → Fin I.length → Bool) (y : Fin 8 → Block) :
    I.Transcript :=
  fun k => ((Fate.reached v (List.finRange 8))[k.val]?).map fun l => (sent l, (v l).ending (salt l) (y l))

theorem transcript_settle (s : I.Play) (y : Fin 8 → Block) : (I.settle s y (List.finRange 8)).transcript =
    I.transcriptOf (fun l => (s.1 l).verdict) s.2 (fun l => I.sent (s.1 l)) y :=
  funext fun _ => List.getElem?_map

/-- Once the verdicts are fixed, writing a transcript takes no gates. -/
theorem isProj_transcriptOf {α : Type} [Bits α] (v : Fin 8 → Fate) (salt : Fin 8 → Salt)
    {sent : α → Fin 8 → Fin I.length → Bool} {y : α → Fin 8 → Block} (hs : IsProj sent) (hy : IsProj y) :
    IsProj fun a => I.transcriptOf v salt (sent a) (y a) := by
  refine .pi fun k => ?_
  unfold transcriptOf
  cases (Fate.reached v (List.finRange 8))[k.val]? with
  | none => exact .const none
  | some l =>
    have hl : IsProj fun a => y a l := (IsProj.apply l).comp hy
    refine isProj_some (.prodMk ((IsProj.apply l).comp hs) ?_)
    cases v l
    · exact .const none
    · exact .const none
    · exact isProj_some (.prodMk (.const _) (.prodMk (Block.isProj_tag.comp hl) (.const _)))
    · exact isProj_some (.prodMk (.const _) (.prodMk (Block.isProj_tag.comp hl) (isProj_some (Block.isProj_conf.comp hl))))

/-- The other sessions, with their coins wired in: what Eve is shown, from the hash values at their inputs. -/
structure Others (n : ℕ) : Type where
  points : Fin n × Fin 8 → Block
  shown : (Fin n × Fin 8 → Block) → (Fin n → I.Transcript) × Keys n
  wired : IsProj shown

namespace Others
variable {I} (O : I.Others n) (eve : Strategy (Fin n → I.Transcript) n) (j : Fin n)

/-- The same with the transcript `t` for session `j`, which answers a Test with `key`. -/
def beside (Y : Fin n × Fin 8 → Block) (t : I.Transcript) (key : Option Key) : (Fin n → I.Transcript) × Keys n :=
  (update (O.shown Y).1 j t, (O.shown Y).2.set j none key)

/-- By how much Eve prefers the real key of session `j` to a random one, if its coins give `s`. -/
def gain (s : I.Play) : ℝ :=
  (unif Hash).ex fun H => (unif Key).ex fun k =>
    uncurry (eve H) (O.beside j (fun a => H (O.points a)) (I.settled H s).transcript (I.settled H s).bobKey) -
      uncurry (eve H)
        (O.beside j (fun a => H (O.points a)) (I.settled H s).transcript ((I.settled H s).bobKey.map fun _ => k))

theorem gain_eq_zero {s : I.Play} (h : Fate.winner (fun l => (s.1 l).verdict) (List.finRange 8) = none) :
    O.gain eve j s = 0 := by
  have none (H : Hash) : (I.settled H s).bobKey = none := Option.map_eq_none_iff.2 h
  simp only [gain, none, Option.map_none, sub_self, Law.ex_const]

/-- No other session uses these salts. -/
def Fresh (salt : Fin 8 → Salt) : Prop := ∀ l a (x : Fin P.runs → Bool), O.points a ≠ keyInput l (salt l) x

theorem pr_not_fresh (hn : n ≤ 2 ^ 32) : ((unif (Fin 8 → Salt)).pr fun salt => ¬O.Fresh salt) ≤ 1 / 2 ^ 218 := by
  have hn : (n : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hn
  simp only [Fresh, not_forall, not_not]
  refine (Law.pr_exists_le_card_mul_const _ fun l => Law.pr_exists_le_card_mul_const _ fun a =>
    (pr_unif_apply l fun s => ∃ x : Fin P.runs → Bool, O.points a = keyInput l s x).trans_le <|
      pr_string_le fun s s' ⟨x, e⟩ ⟨x', e'⟩ => (keyInput_inj (e.symm.trans e')).2.1).trans ?_
  simp only [Fintype.card_fin, Fintype.card_prod]
  push_cast
  linarith

variable (hn : n ≤ 2 ^ 32) (admissible : I.Admissible) {salt : Fin 8 → Salt} (fresh : O.Fresh salt)
  (B : Fin 8 → Batch P.Messages P.runs) (l : Fin 8)

/-- The setting of batch `l`, if it is accepted and the other batches of the session are `B`. -/
def setting : Setting P (Fin n → I.Transcript) n where
  batch := l
  salt := salt l
  Point := (Fin n × Fin 8) ⊕ Fin 8
  few := by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega
  points := Sum.elim O.points fun l' => if l' = l then fun _ => true else keyInput l' (salt l') (B l').bobString
  apart := by
    rintro (a | l') x e
    · exact fresh l a x e
    · rw [Sum.elim_inr] at e
      split_ifs at e with h
      · cases (congrFun e 0).trans (keyInput_zero _ _ _)
      · exact h (keyInput_inj e).1
  length := I.length
  short := admissible.short
  encode := I.encode
  efficient := admissible.efficient
  shown d := O.beside j (fun a => d.1 (.inl a))
    (I.transcriptOf (update (fun l' => P.verdict (B l')) l .accepted) salt
      (update (fun l' => I.encode (B l').messages) l d.2.1) (update (fun l' => d.1 (.inr l')) l d.2.2))
    (some d.2.2.key)
  wired := by
    have all := IsProj.id (α := ((Fin n × Fin 8) ⊕ Fin 8 → Block) × (Fin I.length → Bool) × Block)
    have others := O.wired.comp (IsProj.pi fun a : Fin n × Fin 8 => (IsProj.apply (Sum.inl a)).comp all.fst)
    have keys := IsProj.pi fun b : Bool =>
      IsProj.ite (b = true) (isProj_some (Block.isProj_key.comp all.snd.snd)) (.const none)
    have transcript := I.isProj_transcriptOf (update (fun l' => P.verdict (B l')) l .accepted) salt
      (IsProj.update l (.const fun l' => I.encode (B l').messages) all.snd.fst)
      (IsProj.update l (IsProj.pi fun l' : Fin 8 => (IsProj.apply (Sum.inr l')).comp all.fst) all.snd.snd)
    exact (others.fst.update j transcript).prodMk (others.snd.update j keys)

theorem gain_eq_setting (first : ∀ l' < l, ¬P.Accepts (B l')) {b : Batch P.Messages P.runs} (accepts : P.Accepts b) :
    O.gain eve j (fun l' => .completed (update B l b l'), salt) =
      (O.setting j hn admissible fresh B l).gain eve b.messages b.bobString := by
  refine Law.ex_congr _ fun H => Law.ex_congr _ fun k => ?_
  let R := I.settled H (fun l' => .completed (update B l b l'), salt)
  let y₀ := H (keyInput l (salt l) b.bobString)
  have key : R.bobKey = some y₀.key := by
    have := Fate.winner_eq_some (v := fun l' => P.verdict (update B l b l')) (l := l) (by simp) (by simp [accepts])
      fun l' lt => by simpa [lt.ne] using first l' lt
    simp only [R, settled, settle, Outcome.verdict, this, Option.map_some, point, Outcome.string, update_self, y₀]
  have view (y : Block) (same : ∀ (v : Fate) s, v.ending s y = v.ending s y₀) :
      (O.setting j hn admissible fresh B l).view H b.messages y =
        O.beside j (fun a => H (O.points a)) R.transcript (some y.key) := by
    refine congrArg (O.beside j (fun a => H (O.points a)) · (some y.key)) (Eq.trans ?_ (I.transcript_settle _ _).symm)
    have verdicts : update (fun l' => P.verdict (B l')) l .accepted = fun l' => P.verdict (update B l b l') :=
      funext fun l' => by by_cases h : l' = l <;> simp [h, Protocol.verdict_eq_accepted.2 accepts]
    rw [verdicts]
    refine funext fun _ => Option.map_congr fun l' _ => ?_
    by_cases h : l' = l
    · subst h
      simp only [update_self, sent, Outcome.verdict, point, Outcome.string, same, y₀, setting]
    · simp only [update_of_ne h, sent, Outcome.verdict, point, Outcome.string, setting, Sum.elim_inr, ite_eq_right h]
  change uncurry (eve H) (O.beside j _ R.transcript R.bobKey) - uncurry (eve H) (O.beside j _ R.transcript (R.bobKey.map _)) =
    uncurry (eve H) (Setting.view _ H _ y₀) - uncurry (eve H) (Setting.view _ H _ (y₀.withKey k))
  rw [view y₀ fun _ _ => rfl, view _ fun v s => v.ending_withKey s y₀ k, key, Block.key_withKey]
  rfl

include hn in
/-- If an accepted batch gives Eve at most `e` in every setting, a session gives her little more. -/
theorem abs_ex_gain_le {q e f : ℝ} {asked : Finset (Fin n)} (ordinary : eve.Ordinary q asked) (admissible : I.Admissible)
    (fails : (P.batch.pr fun B => ¬P.Accepts B) ≤ f) (hf : f < 1) (he : 0 ≤ e)
    (bound : ∀ C : Setting P (Fin n → I.Transcript) n, (P.onAccepted fun m x => |C.gain eve m x|) ≤ e) :
    |(law I.play).ex (O.gain eve j)| ≤ e / (1 - f) + 1 / 2 ^ 218 + 1 / 2 ^ 256 := by
  obtain ⟨joint, played, exact, coupled, -⟩ := admissible.faithful
  have pos : 0 < 1 - f := by linarith
  have one (s : I.Play) : |O.gain eve j s| ≤ 1 := Law.abs_ex_le_const _ fun _ => Law.abs_ex_le_const _ fun _ =>
    abs_sub_le_of_nonneg_of_le (ordinary.nonneg ..) (ordinary.le_one ..) (ordinary.nonneg ..) (ordinary.le_one ..)
  have coupling := sub_le_iff_le_add'.1
    (abs_le.1 (played.abs_ex_sub_le (φ := fun s => |O.gain eve j s|) (fun _ => abs_nonneg _) one)).2
  refine ((Law.abs_ex_le _ _).trans coupling).trans (add_le_add ?_ le_rfl)
  rw [Law.ex_prod']
  refine (Law.ex_le_add_pr _ (bad := fun salt => ¬O.Fresh salt) (by positivity)
    (fun _ => Law.ex_le_const _ fun _ => one _) fun salt fresh => ?_).trans (add_le_add le_rfl (O.pr_not_fresh hn))
  calc _ ≤ (joint.map Prod.snd).ex fun B => |O.gain eve j (fun l => .completed (B l), salt)| := by
        rw [Law.ex_map, Law.ex_map]
        refine Law.ex_mono_support _ fun x hx => ?_
        by_cases none : Fate.winner (fun l => (x.1 l).verdict) (List.finRange 8) = none
        · rw [O.gain_eq_zero eve j (s := (x.1, salt)) none, abs_zero]
          exact abs_nonneg _
        · simp only [gain, I.settled_eq_exact (coupled x hx) none, le_refl]
    _ ≤ _ := by
        rw [exact]
        refine ex_first_success _ P.Accepts he fails hf 8 _ (fun B none => ?_) fun B l first => ?_
        · exact abs_eq_zero.2 (O.gain_eq_zero eve j (Fate.winner_eq_none (by simpa using none) _))
        · refine le_of_eq_of_le (Law.ex_congr _ fun b => ?_)
            (bound (O.setting j hn admissible (not_not.1 fresh) B l))
          split_ifs with accepts
          exacts [congrArg abs (O.gain_eq_setting eve j hn _ _ B l first accepts), rfl]

end Others
end Implementation
end EKEX
