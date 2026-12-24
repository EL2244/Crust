import Vrf.Symmetric.Ideal.Proof.Gap
import Vrf.Core.Proof.Requests
/-! # Listing and telling -/
noncomputable section
namespace Vrf.Symmetric.Ideal
open Quantum (Tabled)
open Classical Common Vrf.Core Qrom Function Vole Fintype
open scoped ENNReal
variable {Z G K α β σ Q Q' : Type} {V : Z → Type} {RG : G → Type} {R : Q → Type} {R' : Q' → Type} {M : Mode V RG K}

theorem serve_leaves {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (g s) :
    ∀ r ∈ (fixed g (p.serve h s)).support, P r.1 := by
  induction p generalizing s with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hp
  | draw d k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hp b) s r hb
  | ask x k ih => intro r hr; obtain ⟨b, -, hb⟩ := (mem_fixed_bind g).1 hr; exact ih _ (hp _) _ r hb
theorem count_le (l : List α) (p q r : α → Bool) (hp : ∀ x, p x → q x) (hr : ∀ x, r x → q x) (h : ∀ x, p x → r x → False) :
    l.countP p + (l.filter r).length ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := hp x; have := hr x; have := h x
    cases e1 : p x <;> cases e2 : q x <;> cases e3 : r x <;> simp_all <;> omega
theorem split_nonneg {q d h n : ℕ} {ε η : ℝ} (hε : 0 ≤ ε) : 0 ≤ split q d h n ε η := by
  have : 0 ≤ max (2 * ε) η := le_max_of_le_left (by linarith)
  unfold split; positivity
theorem Mode.Load.nonneg {μ m ε} (h : M.Load μ m ε) : 0 ≤ ε := le_trans (by positivity) h.2.1

/-! ## Listing -/
abbrev GA (M : Mode V RG K) : Empty ⊕ M.In × M.X → Type := Two (fun _ => Unit) fun _ => Unit
def gans : (a : Empty ⊕ M.In × M.X) → GA M a | .inl a => a.elim | .inr _ => ()
abbrev gsee : Option M.Key → (p : Empty) → Unit := fun _ _ => ()
def tries (l : Log M (GA M) fun _ : Empty => Unit) : List (M.In × M.X) :=
  l.filterMap fun | ⟨.act (.inr g), _⟩ => some g | _ => none
theorem early_le (g pt P) {p : Prog _ (Rep M (GA M) fun _ : Empty => Unit) α} {n}
    (hp : Law.Calls (Mode.guesses (S := M.keyed.values.guessing)) p n) :
    mean (fixed g (p.serve (below M gans pt gsee P none) ([], []))) (fun r => ind (M.keyed.Early r.2.2)) ≤ n / card M.X := by
  let δ : ℝ≥0∞ := (card M.X : ℝ≥0∞)⁻¹
  let Inv (s : St M (GA M) fun _ : Empty => Unit) := ∀ e ∈ s.1, ⟨.output e.1, some e.2.2⟩ ∈ s.2
  let cnt (s : St M (GA M) fun _ : Empty => Unit) := (tries s.2).countP fun x => ∀ e ∈ s.1, e.1 ≠ x.1
  let Ψ (r : ℕ) (s : St M (GA M) fun _ : Empty => Unit) := ind (M.keyed.Early s.2 ∨ ¬ Inv s) + ((cnt s + r : ℕ) : ℝ≥0∞) * δ
  have mono (r j s) : Ψ r s ≤ Ψ (r + j) s := add_le_add_right (by gcongr; omega) _
  refine (potential g (Inv := fun _ => True) (Ψ := Ψ) (φ := fun s => ind (M.keyed.Early s.2)) (fun r s => le_add_right
    (ind_mono .inl)) (fun _ _ _ _ _ => trivial) (fun x s r _ => ?_) hp trivial).trans
    (by simp [Ψ, Inv, cnt, tries, Keyed.Early, δ, div_eq_mul_inv])
  have tail {c : M.In × Option M.X} {x y l'} (h : (⟨.act (.inr (x, y)), ()⟩ :: l' : Log M (GA M) fun _ : Empty => Unit) <:+ ⟨.output c.1, c.2⟩ :: s.2) :
      ⟨.act (.inr (x, y)), ()⟩ :: l' <:+ s.2 := (List.suffix_cons_iff.1 h).resolve_left fun e => by cases e
  refine step gans gsee g pt P x s (Ψ r) (mono ..) ?_ ?_ ?_
  · rintro (a | a) rfl
    · exact a.elim
    refine add_le_add (ind_mono fun h => by_contra fun no => ?_) (by
      have : cnt (s.1, ⟨.act (.inr a), ()⟩ :: s.2) ≤ cnt s + 1 := by
        simp only [cnt, tries, List.filterMap_cons, List.countP_cons]; split <;> omega
      exact mul_le_mul_left (Nat.cast_le.2 ((Nat.add_le_add_right this r).trans (le_of_eq (Nat.add_right_comm ..)))) _)
    simp only [not_or, not_not] at no
    rcases h with ⟨x, y, l', a, b, c⟩ | h
    · have c := (List.mem_cons.1 c).resolve_left fun e => by cases e
      rcases List.suffix_cons_iff.1 a with e | e
      · exact b.2 _ ((List.cons.inj e).2 ▸ c)
      · exact no.1 ⟨x, y, l', e, b, c⟩
    · exact h fun e he => List.mem_cons_of_mem _ (no.2 e he)
  · rintro e he rfl
    refine add_le_add (ind_mono fun h => by_contra fun no => ?_) le_rfl
    simp only [not_or, not_not] at no
    rcases h with ⟨x, y, l', a, b, c⟩ | h
    · exact no.1 ⟨x, y, l', tail (c := (_, _)) a, b, (List.mem_cons.1 c).elim (· ▸ no.2 e he) id⟩
    · exact h fun e he => List.mem_cons_of_mem _ (no.2 e he)
  · rintro a h rfl ne
    let mine := (tries s.2).filter fun x => x.1 = a
    have c1 (y) : cnt (s.1 ++ [(a, h, y)], ⟨.output a, some y⟩ :: s.2) + mine.length ≤ cnt s := by
      refine count_le (tries s.2) _ _ _ (fun x u => ?_) (fun x u => ?_) fun x u v => ?_
      · simp only [decide_eq_true_eq] at u ⊢; exact fun e he => u e (List.mem_append_left _ he)
      · simp only [decide_eq_true_eq] at u ⊢; exact u ▸ ne
      · simp only [decide_eq_true_eq] at u v; exact u (a, h, y) (by simp) v.symm
    refine (mean_mono _ fun y _ => add_le_add (b := ind (M.keyed.Early s.2 ∨ ¬ Inv s) + (mine.map fun x => ind (y = x.2)).sum)
      (d := ((cnt s - mine.length + r : ℕ) : ℝ≥0∞) * δ) ((ind_mono ?_).trans ((ind_or_le _ _).trans
        (add_le_add_right (Modes.ind_list _ _) _))) (by have := c1 y; gcongr; omega)).trans ?_
    · refine fun h => by_contra fun no => ?_
      simp only [not_or, not_not, not_exists, not_and] at no
      rcases h with ⟨x, y', l', u, b, c⟩ | h
      · rcases List.mem_cons.1 c with e | c
        · cases e
          exact no.2 (_, _) (List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨_, (tail (c := (_, _)) u).subset List.mem_cons_self, rfl⟩,
            by simp⟩) rfl
        · exact no.1.1 ⟨x, y', l', tail (c := (_, _)) u, b, c⟩
      · refine h fun e he => (List.mem_append.1 he).elim (fun he => List.mem_cons_of_mem _ (no.1.2 e he)) fun he => ?_
        rw [List.mem_singleton.1 he]; exact List.mem_cons_self
    · rw [mean_add_const, mean_add, mean_const, Modes.mean_list _ _ fun (x : M.In × M.X) y => ind (y = x.2), add_assoc]
      refine add_le_add_right ((add_le_add_left (Modes.list_le _ (c := δ) fun e _ => by
        rw [mean_ind_eq, unif_apply]) _).trans (le_of_eq ?_)) _
      have := c1 0
      rw [← add_mul, ← Nat.cast_add]
      congr 2
      show _ = cnt s + r
      omega
theorem one_le {E : Env Q R} (hE : Tabled E fun _ => true) {p : Prog Q R Prop} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ g, fixed g p True ≤ .ofReal c) : E.Pr p ≤ c := by
  simpa using Proof.linear Finset.univ (fun _ : Unit => 1) (fun _ => p) c hE fun g => by
    simpa using Env.pr_le_ofReal _ hc (by rw [Env.law_fixed]; exact h g)
/-- The listing game, from its gap to the game with no key. -/
theorem listing_le {ν E η c} (hE : Whole E) (hη : M.Guess η) {B : M.keyed.values.guessing.Player (List _)} {g g' : ℕ}
    (hg : ∀ pk, Law.Calls (Mode.guesses (S := M.keyed.values.guessing)) (B pk) g) (hl : ∀ pk, Leaves (·.length ≤ g') (B pk))
    (a : |(M.world ν E).Pr (real M gans gsee B fun w k l => M.offset k ∈ w ∨ M.keyed.Early l) - (beside (.random ν) E).Pr
      (keyless M gans gsee B fun _ k r => M.offset k ∈ r.1.1 ∨ M.keyed.Early r.1.2.2)| ≤ c) :
    M.keyed.listing (M.world ν E) B ≤ c + g / card M.X + g' * η := by
  have r : M.keyed.listing (M.world ν E) B = (M.world ν E).Pr (real M gans gsee B fun w k l => M.offset k ∈ w ∨ M.keyed.Early l) := by
    have : M.keyed.values.guessing.host = honest M gans gsee := funext₂ fun c s => by
      rcases c with _ | _ | (a | _) | a <;> first | rfl | exact a.elim
    simp only [Keyed.listing, System.chance, System.game, Quantum.Code.run, this, bind_map_left, real]; rfl
  have η0 : 0 ≤ η := le_trans ENNReal.toReal_nonneg (hη (M.offset 0))
  have i : (beside (.random ν) E).Pr (keyless M gans gsee B fun _ k r => M.offset k ∈ r.1.1 ∨ M.keyed.Early r.1.2.2) ≤
      g / card M.X + g' * η := one_le (tabled hE) (by positivity) fun t => by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos (by exact_mod_cast card_pos),
      ENNReal.ofReal_mul (by positivity)]
    simp only [ENNReal.ofReal_natCast, ← mean_ind_true, keyless, idle, mean_fixed, mean_fixed_map,
      show ∀ (β : Type) (p : PMF β), fixed t (sample p) = p from fun _ _ => PMF.bind_pure _, mean_const]
    refine mean_le _ fun pk _ => ?_
    rw [mean_comm]
    refine mean_le _ fun P _ => (mean_mono _ fun k _ => mean_ind_or_le _ _ _).trans ?_
    rw [mean_add, mean_const, add_comm, mean_comm]
    refine add_le_add (early_le t _ P (hg pk)) (mean_le _ fun r hr => (mean_mono _ fun k _ => (ind_mono (by simp)).trans
      (Modes.ind_list r.1 fun x => M.offset k = x)).trans ?_)
    rw [Modes.mean_list _ _ fun x k => ind (M.offset k = x)]
    refine (Modes.list_le _ (c := .ofReal η) fun x _ => ?_).trans (by gcongr; exact_mod_cast serve_leaves (hl pk) _ _ _ r hr)
    rw [mean_ind]
    exact (ENNReal.ofReal_toReal (by rw [← mean_ind]; exact mean_ind_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal (hη x))
  rw [r]; linarith [(abs_le.1 a).2]
theorem marksL (c) : M.keyed.values.guessing.mark c = mark c ∧ Mode.onP (S := M.keyed.values.guessing) c = onP c ∧
    Mode.onH (S := M.keyed.values.guessing) c = onH c ∧ Mode.requests (S := M.keyed.values.guessing) c = req c := by
  rcases c with ((_ | _) | _) | _ | _ | _ <;> exact ⟨rfl, rfl, rfl, rfl⟩
theorem listing (hT : Select.Tuples) : Listing := by
  intro Z G K V RG _ M ν E μ m ε η ok hE hε hη B q d h q' d' u n g g' ⟨b1, b2, b3⟩ hg hl
  rw [funext fun c => (marksL c).1] at b1 b2
  rw [funext fun c => (marksL c).2.1] at b1; rw [funext fun c => (marksL c).2.2.1] at b2; rw [funext fun c => (marksL c).2.2.2] at b3
  refine (listing_le hE hη hg hl (gap gans gsee Keyed.inGames.1 hT ok hE (η := 0) hε (·.elim) b1 b2 b3
    (by have := hε.nonneg; positivity) _)).trans_eq ?_
  simp only [split, Nat.cast_add, Nat.cast_one, add_assoc]

/-! ## Telling -/
abbrev tans : (a : Empty) → Unit := fun _ => ()
def tsee (ok : Option M.Key) (g : K) : Option M.Key := ok.bind fun k => if g = M.offset k then some k else none
theorem blank_eq (g pk P ν) (p : Prog _ (Rep M (fun _ : Empty => Unit) fun _ : K => Option M.Key) Prop) (l T s)
    (hs : ∀ x, T (.inr x) = (s.1.find? (·.1 = x)).map (·.2.2)) :
    mean (fixed (join g (both P)) ((p.serve ((M.keyed.blank ν).game fun _ => unif M.X).host ((), l)).serve
      (keeps ((M.keyed.blank ν).game fun _ => unif M.X).ν) T)) (fun r => ind r.1.1) =
      mean (fixed g (p.serve (below M tans (M.inputAt pk) tsee P none) s)) fun r => ind r.1 := by
  induction p generalizing l T s with
  | ret a => exact (mean_pure _ _).trans (mean_pure (a, s) fun r => ind r.1).symm
  | draw d f ih => exact (mean_bind _ _ _).trans ((congrArg _ (funext fun b => ih b l T s hs)).trans (mean_bind _ _ _).symm)
  | ask x f ih =>
    rcases x with (z | x) | x | a | x
    iterate 2 exact ih _ l T s hs
    · show mean (fixed _ ((keeps ((M.keyed.blank ν).game fun _ => unif M.X).ν (.inr (.inr x)) T).bind fun r : M.X × _ =>
        ((f (some r.1)).serve _ ((), l)).serve _ r.2)) _ = _
      have := hs x
      simp only [Prog.serve, below, owner, keeps]
      split <;> rename_i h1 <;> split <;> rename_i h2 <;> rw [h1, h2] at this <;> cases this
      · exact ih _ l T (s.1, _) hs
      · refine (mean_bind _ _ _).trans (.trans (congrArg _ (funext fun y : M.X => ih _ l _ (s.1 ++ [(x, M.block _ (g (.inl (M.inputAt pk x))), y)],
          ⟨.output x, some y⟩ :: s.2)
          fun x' => ?_)) ?_)
        · by_cases e : x' = x
          · subst e; simp [List.find?_append, h2]; exact update_self ..
          · simp [List.find?_append, Ne.symm e]; exact (Proof.up_ne fun u => e (Sum.inr.inj u)).trans (hs x')
        · exact (mean_coin M g _).symm.trans (mean_fixed g (coin M) _ _).symm
    · exact a.elim
    · exact ih _ l T s hs
theorem telling_eq {ν E} (hE : Whole E) (B : M.keyed.tested.Player Prop) : M.keyed.telling (M.world ν E) (unif _) (unif _) B =
    |(M.world ν E).Pr (real M tans tsee B fun a _ _ => a) - (beside (.random ν) E).Pr (keyless M tans tsee B fun _ _ r => r.1.1)| := by
  have r : M.keyed.tested.real (M.world ν E) B = (M.world ν E).Pr (real M tans tsee B fun a _ _ => a) := by
    have : M.keyed.tested.host = honest M tans tsee := funext₂ fun c s => by
      rcases c with _ | _ | a | _ <;> first | rfl | exact a.elim
    simp only [Proof.realIsChance _ _ _ _ _, System.chance, System.game, Quantum.Code.run, this, bind_map_left, real]; rfl
  have i : (M.world ν E).Pr (((M.keyed.blank (unif _)).game fun _ => unif M.X).run B ()) =
      (beside (.random ν) E).Pr (keyless M tans tsee B fun _ _ r => r.1.1) := by
    rw [Env.Pr, Mode.world, idealPerm, law_table]
    refine Proof.pr_eq (tabled hE) fun g => ?_
    simp only [← mean_ind_true, keyless, idle, mean_fixed, mean_fixed_map, fixed_drop, Layer.run, aside,
      show ∀ (β : Type) (p : PMF β), fixed g (sample p) = p from fun _ _ => PMF.bind_pure _, mean_const]
    rw [mean_comm]
    refine congrArg _ (funext fun P => (mean_bind _ _ _).trans (congrArg _ (funext fun pk => ?_)))
    rw [← blank_eq g pk P (unif _) (B pk) [] (fun _ => none) ([], []) fun _ => rfl]
    show mean (fixed _ (Prog.serve _ ((B pk).serve _ ((), []) >>= _) _)) _ = _
    erw [serve_seq, mean_fixed]
    exact congrArg _ (funext fun r => mean_pure _ _)
  rw [Keyed.telling, System.Sim.delta, r, i]
theorem marksT (c) : M.keyed.tested.mark c = mark c ∧ Mode.onP (S := M.keyed.tested) c = onP c ∧
    Mode.onH (S := M.keyed.tested) c = onH c ∧ Mode.requests (S := M.keyed.tested) c = req c := by
  rcases c with ((_ | _) | _) | _ | _ | _ <;> exact ⟨rfl, rfl, rfl, rfl⟩
theorem tsee_le {η} (hη : M.Guess η) (x) : mass (unif M.Key) {s | tsee (some s) x ≠ tsee none x} ≤ η := by
  convert hη x using 3; simp [tsee, eq_comm]
theorem telling (hT : Select.Tuples) : Telling := by
  intro Z G K V RG _ M ν E μ m ε η ok hE hε hη B q d h q' d' u n ⟨b1, b2, b3⟩
  rw [funext fun c => (marksT c).1] at b1 b2
  rw [funext fun c => (marksT c).2.1] at b1; rw [funext fun c => (marksT c).2.2.1] at b2; rw [funext fun c => (marksT c).2.2.2] at b3
  have t := tsee_le hη
  rw [telling_eq hE, add_assoc, ← min_add_add_right]
  have W : 0 ≤ work q (max d (n + 1 : ℕ)) h := sq_nonneg _
  have := hε.nonneg
  refine le_min ((gap tans tsee Keyed.inGames.1 hT ok hE hε t b1 b2 b3 (by simpa [split] using split_nonneg this) _).trans ?_)
    ((gap tans tsee Keyed.inGames.2 hT ok hE hε t b1 b2 b3 (by positivity) _).trans ?_) <;> simp [split, rounds]
end Vrf.Symmetric.Ideal
