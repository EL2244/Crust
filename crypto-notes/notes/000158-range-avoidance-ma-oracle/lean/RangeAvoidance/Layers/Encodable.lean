import RangeAvoidance.Layers.Rules
import Shared.Probability.Events

/-!
# Building encodings

Several tables can be encoded side by side. And once Arthur can read a table that he trusts to have a certain form, he can
add checks of his own to narrow that form down.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

/-- An event at some neighbour is at most `h + 1` times as likely as the event at the position itself. -/
theorem pr_exists_neighbour_le {h : ℕ} (P : Str h → Prop) :
    ((unif (Str h)).pr fun a => ∃ j, P (neighbour a j)) ≤ (h + 1) * (unif (Str h)).pr P := by
  simpa using (unif (Str h)).pr_exists_le_card_mul_const (E := fun j a => P (neighbour a j))
    fun j => (pr_unif_comp (law_add_right (Ω := Str h) fun i => if j = some i then 1 else 0) P).le

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {h : α → ℕ} {β γ δ σ ι : α → Type} [∀ p, Coded (β p)]
  [∀ p, Coded (γ p)] [∀ p, Coded (δ p)] [∀ p, Coded (σ p)] [∀ p, Coded (ι p)]
  {F : ∀ p, (Str (h p) → β p) → Str (h p) → γ p}

theorem Layers.Efficient.inLayers {L : ∀ p, Layers (h p) (β p)} (hL : Layers.Efficient e L) :
    InLayers e fun p T => (L p).run T (L p).depth := ⟨L, fun _ s => s, hL, .var, fun _ _ _ => rfl⟩

theorem Encoding.Efficient.pull {E : ∀ p, Encoding (F p)} (hE : Encoding.Efficient e E) (φ : α' → α)
    (hφ : PTree e' fun p => e (φ p)) : Encoding.Efficient e' fun p => E (φ p) :=
  ⟨hE.layers.pull φ hφ, hE.test.pull _ (hφ.ext_map fun p => Str (h p) × Around (h p) (Str (E p).width)),
    hE.read.pull _ (hφ.ext_map fun p => Str (E p).width), hE.loss.pull φ hφ⟩

namespace Encodable

theorem inLayers (hF : Encodable e F) : InLayers e F :=
  let ⟨E, hE⟩ := hF
  ⟨_, fun p => (E p).read, hE.layers, hE.read, fun p => (E p).read_honest⟩

/-- An encoding `P` may have entries of any type. -/
theorem of_inLayers {P : ∀ p, (Str (h p) → β p) → Str (h p) → σ p} (hP : InLayers e P) (hh : PTime e h)
    (test : ∀ p, Str (h p) → Around (h p) (σ p) → Prop) (read : ∀ p, σ p → γ p) (loss : α → ℕ)
    (htest : PDec (ext e fun p => Str (h p) × Around (h p) (σ p)) fun x => test x.1 x.2.1 x.2.2)
    (hread : PTime (ext e σ) fun x => read x.1 x.2) (hloss : PTime e loss)
    (test_honest : ∀ p T a, test p a (around (P p T) a)) (read_honest : ∀ p T a, read p (P p T a) = F p T a)
    (sound : ∀ p (E : Str (h p) → σ p), ∃ T, ((unif (Str (h p))).pr fun a => read p (E a) ≠ F p T a) ≤
      loss p * (unif (Str (h p))).pr fun a => ¬test p a (around E a)) : Encodable e F := by
  classical
  obtain ⟨L, finish, hL, _, right⟩ := hP
  refine ⟨fun p =>
    { toLayers := L p
      test := fun a v => decide (test p a fun j => finish p (v j))
      read := fun s => read p (finish p s)
      loss := loss p
      test_honest := fun T a => decide_eq_true (by simp only [around, right]; exact test_honest p T a)
      read_honest := fun T a => (congrArg _ (right p T a)).trans (read_honest p T a)
      sound := fun E => by simp only [decide_eq_false_iff_not]; exact sound p fun a => finish p (E a) },
    hL, by dsimp only; ptime, by dsimp only; ptime, hloss⟩

/-- Polynomially many tables are encoded side by side. -/
theorem each [∀ p, Finite (ι p)] (hF : Encodable e F) (hh : PTime e h) (hι : Listed e ι) :
    Encodable e fun p (T : Str (h p) → ι p → β p) a i => F p (fun a => T a i) a := by
  have (p : α) := Fintype.ofFinite (ι p)
  obtain ⟨E, hE, _, _, _⟩ := hF
  refine of_inLayers (hE.inLayers.each hh hι) hh (fun p a v => ∀ i, (E p).test a (fun j => v j i) = true)
    (fun p x i => (E p).read (x i)) (fun p => Fintype.card (ι p) * (E p).loss) (by ptime) (by ptime) (by ptime)
    (fun p T a i => (E p).test_honest _ a) (fun p T a => funext fun i => (E p).read_honest _ a) fun p S => ?_
  choose T close using fun i => (E p).sound fun a => S a i
  refine ⟨fun a i => T i a, ?_⟩
  rw [Nat.cast_mul, mul_assoc]
  refine le_trans (Law.pr_mono _ fun a ne => ?_) (Law.pr_exists_le_card_mul_const _ fun i => (close i).trans
    (mul_le_mul_of_nonneg_left (Law.pr_mono _ fun a fails all => ?_) (Nat.cast_nonneg _)))
  · exact Function.ne_iff.1 ne
  · exact Bool.false_ne_true (fails.symm.trans (all i))

/-- Suppose that Arthur can read `G S` for a table `S` of Merlin's choice, and has a local check on it. If the check can pass
at more than half of the positions only when `G S` spells out a value of `F`, then Arthur can read `F`. The honest Merlin
chooses `S = H T`. -/
theorem of_check [∀ p, Nonempty (β p)] {G : ∀ p, (Str (h p) → δ p) → Str (h p) → σ p}
    {H : ∀ p, (Str (h p) → β p) → Str (h p) → δ p} (hG : Encodable e G) (hH : InLayers e H) (hh : PTime e h)
    (check : ∀ p, Str (h p) → Around (h p) (σ p) → Prop) (out : ∀ p, σ p → γ p)
    (hcheck : PDec (ext e fun p => Str (h p) × Around (h p) (σ p)) fun x => check x.1 x.2.1 x.2.2)
    (hout : PTime (ext e σ) fun x => out x.1 x.2)
    (check_honest : ∀ p T a, check p a (around (G p (H p T)) a)) (out_honest : ∀ p T a, out p (G p (H p T) a) = F p T a)
    (sound : ∀ p S, 1 / 2 < (unif (Str (h p))).pr (fun a => check p a (around (G p S) a)) →
      ∃ T, ∀ a, out p (G p S a) = F p T a) : Encodable e F := by
  obtain ⟨E, hE, _, _, _⟩ := hG
  refine of_inLayers (hH.andThen hE.inLayers hh) hh
    (fun p a v => (E p).test a v = true ∧ check p a fun j => (E p).read (v j)) (fun p s => out p ((E p).read s))
    (fun p => 2 * (1 + (h p + 1) * (E p).loss)) (by ptime) (by ptime) (by ptime)
    (fun p T a => ⟨(E p).test_honest _ a, by simp only [around, (E p).read_honest]; exact check_honest p T a⟩)
    (fun p T a => (congrArg _ ((E p).read_honest _ a)).trans (out_honest p T a)) fun p P => ?_
  obtain ⟨S, close⟩ := (E p).sound P
  generalize hf : ((unif (Str (h p))).pr fun a =>
    ¬((E p).test a (around P a) = true ∧ check p a fun j => (E p).read (around P a j))) = f
  have f0 : 0 ≤ f := hf ▸ Law.pr_nonneg _ _
  have lf0 : 0 ≤ (E p).loss * f := mul_nonneg (Nat.cast_nonneg _) f0
  have hlf0 : 0 ≤ h p * ((E p).loss * f) := mul_nonneg (Nat.cast_nonneg _) lf0
  have wrong : ((unif (Str (h p))).pr fun a => (E p).read (P a) ≠ G p S a) ≤ (E p).loss * f :=
    close.trans (mul_le_mul_of_nonneg_left (hf ▸ Law.pr_mono _ fun a fails => by simp [fails]) (Nat.cast_nonneg _))
  -- The check fails on `G S` only where the test fails, or next to an entry that is read wrongly.
  have fails : ((unif (Str (h p))).pr fun a => ¬check p a (around (G p S) a)) ≤
      f + (unif (Str (h p))).pr fun a => ∃ j, (E p).read (P (neighbour a j)) ≠ G p S (neighbour a j) := by
    refine hf ▸ Law.pr_le_add _ fun a no => or_iff_not_imp_right.2 fun right passes => no ?_
    have same : (fun j => (E p).read (around P a j)) = around (G p S) a :=
      funext fun j => not_not.1 fun ne => right ⟨j, ne⟩
    exact same ▸ passes.2
  have near := (pr_exists_neighbour_le fun a => (E p).read (P a) ≠ G p S a).trans
    (mul_le_mul_of_nonneg_left wrong (by positivity))
  rw [Law.pr_not] at fails
  push_cast
  by_cases often : 1 / 2 < (unif (Str (h p))).pr fun a => check p a (around (G p S) a)
  · obtain ⟨T, spells⟩ := sound p S often
    exact ⟨T, ((Law.pr_mono _ fun a ne eq => ne (by rw [eq, spells])).trans wrong).trans (by linarith)⟩
  · exact ⟨Classical.ofNonempty, (Law.pr_le_one _ _).trans (by linarith [not_lt.1 often])⟩

end Encodable

end RangeAvoidance
