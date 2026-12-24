import Vrf.Symmetric.Sharp.Proof.Touch
import Vrf.Symmetric.Ideal.Proof.Games
import Vrf.Symmetric.Sharp.Statement
/-! # The real game, the game with no key, and the game between them -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Symmetric.Sharp
open Quantum (Tabled)
open Classical Common Vrf.Core Function Fintype Vrf.Symmetric.Ideal Vole Qrom
open scoped ENNReal
variable {Z G K α : Type} {V : Z → Type} {RG : G → Type} {M : Mode V RG K} {Act Peek : Type} {Ans : Act → Type} {Seen : Peek → Type}
  {ν : (z : Z) → PMF (V z)} {E : Env G RG}
theorem pr_le_add {Q : Type} {R : Q → Type} {E : Env Q R} (hE : Tabled E fun _ => true) {p p' : Prog Q R Prop} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ g, fixed g p True ≤ fixed g p' True + .ofReal c) : E.Pr p ≤ E.Pr p' + c := by
  have := Proof.linear Finset.univ (fun b : Bool => if b then 1 else -1) (fun b => if b then p else p') c hE fun g => by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) (h g)
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc] at this
    simp only [Fintype.sum_bool, Env.Pr, Env.law_fixed, if_true, Bool.false_eq_true, if_false]; linarith
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at this; linarith
variable (ans : (a : Act) → Ans a) (see : Option M.Key → (p : Peek) → Seen p) (B : M.S × M.R → Prog _ (Ideal.Rep M Ans Seen) α)
def masked (ω : List M.X) (pk : M.S × M.R) := (B pk).serve mask ([], ω, [])
/-- The game with no key and no call of P. -/
def between (n : ℕ) (W : List M.X → M.S × M.R → M.Key → Idle M (α × Held M Peek) Ans Seen → Prop) : Prog (Z ⊕ G) (Two V RG) Prop :=
  sample (draws M.X n) >>= fun ω => keyless M ans see (masked B ω) (W ω)
theorem fixed_between (ok : M.Ok ν) (g n W) : fixed g (between ans see B n W) True = mean (unif _) fun pk => mean (unif M.Key) fun k =>
    mean (unif _) fun P => mean (draws M.X n) fun ω => mean (blind ans (see none) g (M.inputAt pk) P (B pk) ([], ω, []) ([], [])) fun z =>
      ind (W ω pk k (z, val g (M.hash (M.seedAt pk.1)), val g (M.target pk))) := by
  have nd (z) : NoDraw (M.hash z) := noDraw_map _ (noDraw_call _)
  simp only [← mean_ind_true, between, keyless, idle, mean_fixed_sample, mean_fixed_map, fixed_bind_val g (nd _),
    fixed_bind_val g (ok.plain _).1]
  rw [mean_comm]; refine congrArg _ (funext fun pk => ?_)
  rw [mean_comm]; refine congrArg _ (funext fun k => ?_)
  rw [mean_comm]; rfl
theorem cast_err (a b : ℕ) : (a * (b + a) / card M.X : ℝ≥0∞) = .ofReal (a * (b + a) / card M.X) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast card_pos), ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_mul]
  simp only [ENNReal.ofReal_natCast]
variable {B} {r : ℕ} (hr : ∀ pk, Law.Calls (fun x => onP x || req x) (B pk) r) (W : α → M.Key → Log M Ans Seen → Prop)
include hr
theorem real_ge (ok : M.Ok ν) (hE : Whole E) : (beside (.random ν) E).Pr (between ans see B r fun _ _ k z =>
      W z.1.1.1 k z.1.2.2 ∧ ¬ Touched see k z) ≤
    (M.world ν E).Pr (real M ans see B W) + r * ((1 : ℕ) + r) / card M.X := by
  rw [real_eq ans see B ok hE]
  refine pr_le_add (tabled hE) (by positivity) fun g => ?_
  rw [fixed_between ans see B ok, ← cast_err]
  simp only [← mean_ind_true (fixed ..), Ideal.whole, game_eq, mean_fixed_sample, mean_fixed_map, LawfulMonad.bind_assoc, if_true, pure_bind]
  rw [mean_unif_prod, mean_unif_prod, ← mean_add_const]
  refine mean_mono _ fun s _ => ?_
  rw [mean_comm, mean_comm (unif M.R), ← mean_add_const]
  refine mean_mono _ fun k _ => ?_
  have nd (z) : NoDraw (M.hash z) := noDraw_map _ (noDraw_call _)
  simp only [fixed_bind_val g (nd _), fixed_bind_val g (ok.plain _).1, mean_fixed_map]
  erw [mean_target M (ok.onto g s k) _ fun y P => right' ans (see (some k)) (some fun _ => k) g (M.inputAt (s, y)) (fun a l => ind (W a k l)) (B (s, y)) ([], []) P]
  rw [mean_comm]
  refine mean_le _ fun P₀ _ => ?_
  let e := Equiv.ofBijective _ (ok.onto g s k)
  let c := val g (M.hash (M.seedAt s))
  have := fresh (L := []) (fun w => (c + M.inn k, w)) (· (c + M.inn k)) (fun _ _ => Iff.rfl) (ℓ := 0) (by simp [New])
    (I := fun w => left' ans (see (some k)) (see none) [(c + M.inn k, val g (M.target (s, e.symm w)) k)] (some fun _ => k) g
      (M.inputAt (s, e.symm w)) P₀ (fun a l => ind (W a k l)) (B (s, e.symm w)) r [] [] ([], []))
    (fun _ => left_le (fun _ _ => ind_le_one _) ..) fun w => claim (fun _ _ => ind_le_one _) _ r r 1 [] [] ([], []) _ (hr _) le_rfl le_rfl
      fun y => by simp [used, show val g (M.target (s, e.symm w)) k = w from e.apply_symm_apply w]
  rw [wt_nil, one_mul, one_mul, add_zero, ← mean_unif_congr e] at this
  simp only [Equiv.symm_apply_apply, left', ← ind_and] at this
  exact this.trans (add_le_add_left (mean_mono _ fun P _ => mul_le_of_le_one_left' (ind_le_one _)) _)
theorem blank_ge (ok : M.Ok ν) (hE : Whole E) : (beside (.random ν) E).Pr (between ans see B r fun _ _ k z => W z.1.1.1 k z.1.2.2) ≤
    (beside (.random ν) E).Pr (keyless M ans see B fun _ k z => W z.1.1 k z.1.2.2) + r * ((0 : ℕ) + r) / card M.X := by
  refine pr_le_add (tabled hE) (by positivity) fun g => ?_
  rw [fixed_between ans see B ok, ← cast_err]
  have nd (z) : NoDraw (M.hash z) := noDraw_map _ (noDraw_call _)
  simp only [← mean_ind_true (fixed ..), keyless, idle, mean_fixed_sample, mean_fixed_map, fixed_bind_val g (nd _), fixed_bind_val g (ok.plain _).1]
  rw [← mean_add_const]; refine mean_mono _ fun pk _ => ?_
  rw [← mean_add_const]; refine mean_mono _ fun k _ => mean_le _ fun P₀ _ => ?_
  have := claim (ans := ans) (lit := see none) (dark := see none) (base := []) (ok := none) (g := g) (pt := M.inputAt pk) (P₀ := P₀) (φ := fun a l => ind (W a k l))
    (fun _ _ => ind_le_one _) _ r r 0 [] [] ([], []) [] (hr pk) le_rfl le_rfl (by simp [used])
  rw [wt_nil, one_mul, one_mul] at this
  simp only [left', Touch, used, Option.elim_none, List.append_nil, List.not_mem_nil, false_and, exists_false, and_false, List.map_nil, List.nodup_nil,
    not_true, ne_eq, or_self, not_false_eq_true, ind_true, mul_one] at this
  exact this.trans (add_le_add_left (mean_mono _ fun P _ => mul_le_of_le_one_left' (ind_le_one _)) _)
omit hr
variable [∀ z, Fintype (V z)]
theorem touch_le (hT : Select.Tuples) (ok : M.Ok ν) (hE : Whole E) {μ m n h u : ℕ} {ε η : ℝ} (hε : M.Load μ m ε) (η0 : 0 ≤ η)
    (hη : ∀ x, mass (unif M.Key) {s | see (some s) x ≠ see none x} ≤ η) (c : ∀ pk, Law.Calls onP (B pk) h)
    (c' : ∀ pk, Law.Calls onH (B pk) u) (hn : ∀ pk, Law.Calls req (B pk) n) :
    (beside (.random ν) E).Pr (between ans see B r fun _ _ k z => Touched see k z) ≤
      h * max ε η + (u + 2) * (r + 1) / card M.X + (M.rare μ n (u + 2) + M.fat ν E m) := by
  set E' := beside (.random ν) E
  have w : work ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ((u + 2 : ℕ) : ℝ) = u + 2 := by simp [work]; exact Real.sq_sqrt (by positivity)
  have cnt (ω pk) : Counted mark onH 1 0 0 u (masked B ω pk) := (Counted.classical (mask_calls _ (c' pk) _)).mono zero_le_one le_rfl le_rfl le_rfl
  have m0 : 0 ≤ max ε η := le_max_of_le_right η0
  let p₁ := between ans see B r fun _ pk _ z => Scarce μ m n pk z
  let p₂ := between ans see B r fun ω pk k z => Has (Drawn ω k) (points M pk z.2.1 z.1.2.1)
  have a := Proof.linear Finset.univ ![1, -1, -1] ![between ans see B r fun _ _ k z => Touched see k z, p₁, p₂]
    (h * max ε η) (E := E') (tabled hE) fun g => by
    have : fixed g (between ans see B r fun _ _ k z => Touched see k z) True ≤
        fixed g p₁ True + fixed g p₂ True + .ofReal (h * max ε η) := by
      simp only [p₁, p₂, fixed_between ans see B ok, ← mean_add]
      simp only [← mean_add_const]
      refine mean_mono _ fun pk _ => ?_
      rw [mean_comm, mean_comm (unif M.Key)]; refine mean_mono _ fun P _ => ?_
      rw [mean_comm, mean_comm (unif M.Key)]; refine mean_mono _ fun ω _ => ?_
      rw [mean_comm, mean_comm (unif M.Key)]; refine mean_mono _ fun z hz => ?_
      have i := blind_keeps ans (see none) g (M.inputAt pk) P (fun u _ => (∀ x ∈ u.1, x.1 = false → x.2.1 ∈ 0 :: ω) ∧ u.2.1 ⊆ ω) (fun u _ d x i =>
        ⟨List.forall_mem_cons.2 ⟨fun e => by
          obtain rfl : d = false := e
          show u.2.1.headD 0 ∈ _
          cases q : u.2.1 with
          | nil => exact List.mem_cons_self
          | cons a l => exact .tail _ (i.2 (by rw [q]; exact List.mem_cons_self)), i.1⟩, fun _ m => i.2 (List.mem_of_mem_tail m)⟩) (fun _ _ _ i => i)
        (fun _ _ _ _ i => i) (B pk) ([], ω, []) ([], []) ⟨by simp, List.Subset.refl _⟩ z hz
      have len := ((mask_length (c pk) ([], ω, [])).served (under ans (see none) none (M.inputAt pk) P) ([], [])).fixed g z hz
      by_cases s : Scarce μ m n pk (z, val g (M.hash (M.seedAt pk.1)), val g (M.target pk))
      · exact mean_mono _ fun k _ => (ind_le_one _).trans (le_add_right (le_add_right (ind_pos s).ge))
      rw [mean_add_const, mean_add, add_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      refine le_add_left ((mean_mono _ fun k _ => ind_mono fun t => (touch_cases see ok i.1 t).resolve_left s).trans
        ((mean_ind_or_le ..).trans (add_le_add_right ((chosen_le see ok hε hη s).trans ?_) _)))
      gcongr; simpa using len
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩, ENNReal.ofReal_ne_top⟩) this
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ENNReal.ofReal_ne_top, ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      ENNReal.toReal_ofReal (by positivity)] at this
    simp only [Fin.sum_univ_three, Env.Pr, Env.law_fixed, Matrix.cons_val]; linarith
  simp only [Fin.sum_univ_three, Matrix.cons_val] at a
  have a₁ : E'.Pr p₁ ≤ M.rare μ n (u + 2) + M.fat ν E m := by
    have this (ω) := rare_le (B := masked B ω) ans see hT ok hE (μ := μ) (m := m) (cnt ω) fun pk => mask_calls _ (hn pk) _
    rw [w] at this
    refine E'.pr_le_ofReal ((E'.pr_nonneg _).trans (this [])) ((law_sample_true ..).le.trans (mean_le _ fun ω _ => ?_))
    refine le_of_eq_of_le ?_ ((Env.ofReal_pr ..).ge.trans (ENNReal.ofReal_le_ofReal (this ω)))
    simp only [keyless, law_sample_true, mean_const]; rfl
  have a₂ : E'.Pr p₂ ≤ (u + 2) * (r + 1) / card M.X := by
    refine E'.pr_le_ofReal (by positivity) ((law_sample_true ..).le.trans (mean_le _ fun ω hω => (law_sample_true ..).le.trans
      (mean_le _ fun pk _ => (law_sample_true ..).le.trans (mean_le _ fun k _ =>
        (has_le ans see pk hT ok hE (cnt ω pk) _ (drawn_mass ω k)).trans_eq ?_))))
    rw [w, draws_length ω hω, pow_one, mul_div_assoc]
  linarith
theorem pr_split {Q β : Type} {R : Q → Type} (E : Env Q R) (p : Prog Q R β) (A T : β → Prop) :
    E.Pr (A <$> p) + E.Pr ((¬ A ·) <$> p) = 1 ∧ E.Pr (A <$> p) ≤ E.Pr ((fun x => A x ∧ ¬ T x) <$> p) + E.Pr (T <$> p) := by
  simp only [Env.Pr, law_map_true]
  rw [← ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ← ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _),
    ← mean_add, ← mean_add]
  refine ⟨(congrArg _ ((congrArg _ (funext fun x => by by_cases A x <;> simp [*])).trans (mean_const _ 1))).trans rfl,
    ENNReal.toReal_mono (by rw [mean_add]; exact ENNReal.add_ne_top.2 ⟨mean_ind_ne_top _ _, mean_ind_ne_top _ _⟩) (mean_mono _ fun x _ => ?_)⟩
  by_cases A x <;> by_cases T x <;> simp [*]
theorem calls_or {Q β : Type} {R : Q → Type} {o o' : Q → Bool} {p : Prog Q R β} {a b} (c : Law.Calls o p a) (c' : Law.Calls o' p b) :
    Law.Calls (fun x => o x || o' x) p (a + b) := by
  have H := calls_two (h := fun x (_ : Unit) => (·, ()) <$> Common.call x) (k₁ := 1) (k₂ := 1) (c := fun x => o x || o' x)
    (fun x _ => Law.calls_map.2 (Hop.calls_call _ (by cases o x <;> cases o' x <;> simp))) c c' ()
  rw [serve_still (fun x => Common.call x), via_self, one_mul, one_mul] at H
  exact Law.calls_map.1 H
/-- **The gap** between the real game and the game with no key. -/
theorem gap (hT : Select.Tuples) (ok : M.Ok ν) (hE : Whole E) {μ m n h u : ℕ} {ε η : ℝ} (hε : M.Load μ m ε) (η0 : 0 ≤ η)
    (hη : ∀ x, mass (unif M.Key) {s | see (some s) x ≠ see none x} ≤ η) (c : ∀ pk, Law.Calls onP (B pk) h)
    (c' : ∀ pk, Law.Calls onH (B pk) u) (hn : ∀ pk, Law.Calls req (B pk) n) :
    |(M.world ν E).Pr (real M ans see B W) - (beside (.random ν) E).Pr (keyless M ans see B fun _ k r => W r.1.1 k r.1.2.2)| ≤
      h * max ε η + M.meets h u n + M.rare μ n (u + 2) + M.fat ν E m := by
  have hr (pk) := calls_or (c pk) (hn pk)
  let p₁ := M.keyed.keygen >>= fun y => (B y.1).serve (honest M ans see) (y.1, y.2, [])
  let p₂ := sample (unif _) >>= fun pk => sample (unif M.Key) >>= fun k => (k, ·) <$> idle M ans see B pk
  let p₃ := sample (draws M.X (h + n)) >>= fun ω => sample (unif _) >>= fun pk => sample (unif M.Key) >>= fun k =>
    (k, ·) <$> idle M ans see (masked B ω) pk
  have e₁ (W) : real M ans see B W = (fun r => W r.1 r.2.2.1 r.2.2.2) <$> p₁ := by simp only [real, p₁, _root_.map_bind]
  have e₂ (W : M.Key → _ → Prop) : keyless M ans see B (fun _ => W) = (fun r => W r.1 r.2) <$> p₂ := by
    simp only [keyless, p₂, _root_.map_bind, Functor.map_map]
  have e₃ (W : M.Key → _ → Prop) : between ans see B (h + n) (fun _ _ => W) = (fun r => W r.1 r.2) <$> p₃ := by
    simp only [between, keyless, p₃, _root_.map_bind, Functor.map_map]
  have a := real_ge ans see hr W ok hE; have a' := real_ge ans see hr (fun a k l => ¬ W a k l) ok hE
  have b := blank_ge ans see hr W ok hE; have b' := blank_ge ans see hr (fun a k l => ¬ W a k l) ok hE
  have t := touch_le (r := h + n) ans see hT ok hE hε η0 hη c c' hn
  simp only [e₁, e₂, e₃] at a a' b b' t ⊢
  have s₁ := (pr_split (M.world ν E) p₁ (fun r => W r.1 r.2.2.1 r.2.2.2) fun _ => True).1
  have s₂ := (pr_split (beside (.random ν) E) p₂ (fun r => W r.2.1.1 r.1 r.2.1.2.2) fun _ => True).1
  have s₃ := pr_split (beside (.random ν) E) p₃ (fun r => W r.2.1.1.1 r.1 r.2.1.2.2) fun r => Touched see r.1 r.2
  have s₄ := (pr_split (beside (.random ν) E) p₃ (fun r => ¬ W r.2.1.1.1 r.1 r.2.1.2.2) fun r => Touched see r.1 r.2).2
  have n₀ : ((h + n : ℕ) : ℝ) * ((1 : ℕ) + (h + n : ℕ)) / card M.X + (h + n : ℕ) * ((0 : ℕ) + (h + n : ℕ)) / card M.X +
      (u + 2) * ((h + n : ℕ) + 1) / card M.X ≤ M.meets h u n := by
    rw [Mode.meets, ← add_div, ← add_div]; gcongr; push_cast; nlinarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [abs_le]; constructor <;> linarith [s₃.1, s₃.2]
end Vrf.Symmetric.Sharp
