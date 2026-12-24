import InBand.RecursivePadding
import InBand.LoggedPasses
/-! # The same bounds with counters read only up to the first collision -/
namespace Hide
variable {τ : Type} [DecidableEq τ] {N Q Z : Nat}
/-- Bounded and Counted, on each run up to the first flag that is raised -/
def Upto (N Q Z : Nat) : O τ → Table τ → Prop
  | .ret _, _ => True
  | .ask c k, T => match T c with
    | some v => Upto N Q Z (k v) T
    | none => ∀ v < N, Upto N Q Z (k v) (Function.update T c (some v))
  | .coin k, T => ∀ v < N, Upto N Q Z (k v) T
  | .note q z k, T => q ≤ Q ∧ z ≤ Z ∧ Upto N Q Z k T
  | .flag x q k, T => q ≤ Q ∧ (x = false → Upto N Q Z k T)
theorem upto_of (p : O τ) : ∀ T, Bounded N Q Z p T → Counted N Q p T → Upto N Q Z p T := by
  induction p with
  | ret => intros; trivial
  | ask c k ih =>
    intro T; simp only [Bounded, Counted, Upto]; cases T c
    exacts [fun a b v l => ih v _ (a v l) (b v l), ih _ T]
  | coin k ih => exact fun T a b v l => ih v T (a v l) (b v l)
  | note q z k ih => exact fun T a b => ⟨a.1, a.2.1, ih T a.2.2 b⟩
  | flag x q k ih => exact fun T a b => ⟨b.1, fun _ => ih T a b.2⟩
theorem prc_nonneg (hN : 0 < N) (b) (p : O τ) : ∀ T, 0 ≤ prc N Q Z b p T := by
  induction p with
  | ret a => intro T; simp only [prc]; split <;> simp
  | ask c k ih =>
    intro T; simp only [prc]; cases T c
    exacts [avg_const hN 0 ▸ avg_mono fun v _ => ih v _, ih _ T]
  | coin k ih => exact fun T => avg_const hN 0 ▸ avg_mono fun v _ => ih v _
  | note q z k ih => intro T; simp only [prc]; split; exacts [ih T, le_rfl]
  | flag q z k ih => exact ih
theorem upto_one (hN : 0 < N) (b) (p : O τ) : ∀ T, Upto N Q Z p T → 1 ≤ prg N b p T + prc N Q Z (!b) p T + pb N Q Z p T := by
  induction p with
  | ret a => intro T _; cases a <;> cases b <;> simp [prg, prc, pb]
  | ask c k ih =>
    intro T; simp only [prg, prc, pb, Upto]; cases T c
    exacts [fun h => by simp only [← avg_add]; exact avg_const hN 1 ▸ avg_mono fun v l => ih v _ (h v l), ih _ T]
  | coin k ih => intro T h; simp only [prg, prc, pb, ← avg_add]; exact avg_const hN 1 ▸ avg_mono fun v l => ih v _ (h v l)
  | note q z k ih => intro T h; simp only [prg, prc, pb, h.1, h.2.1, and_self, ite_true]; exact ih T h.2.2
  | flag x q k ih =>
    intro T h; simp only [prg, prc, pb, h.1, ite_true]
    cases x; exact ih T (h.2 rfl)
    have := prc_nonneg (Q := Q) (Z := Z) hN (!b) k T; simp; linarith
theorem real_le' (hN : 0 < N) (b) (p : Play τ) (h : Upto N Q Z (ideal p .init) fun _ => none) (s)
    (hs : (ideal p .init).supp N ⊆ s) :
    pr N b (real p) (fun _ => none) ≤ Ex N s (fun ω => prg N b (ideal p .init) (Tω ω)) + 2 * Q * Z / N := by
  have h1 : prc N Q Z (!b) (ideal p .init) (fun _ => none) ≤ pr N (!b) (real p) (fun _ => none) + Q * Z / N := by
    have := le_play (Q := Q) (Z := Z) (b := !b) hN p .init (fun _ => none) wf_init (by simp [Closed, St.init])
    have e : simT (τ := τ) (fun _ => none) (fun _ => none) = fun _ => none := rfl
    simpa [Le, Phi, St.init, Ex, Good, tb, cst, e, mul_comm] using this
  have h2 := upto_one hN b _ _ h
  have h3 := bad_le (Q := Q) (Z := Z) hN p
  have h4 := pr_add hN (real p) (fun _ => none)
  rw [prg_eager hN b _ _ s (by simp) fun c hc _ => hs hc] at h2
  have e : (2 * Q * Z / N : ℚ) = Q * Z / N + Q * Z / N := by ring
  change _ ≤ Ex N s (fun ω => prg N b (ideal p .init) (Tω ω)) + _ + _ at h2
  cases b <;> simp only [Bool.not_true, Bool.not_false] at * <;> linarith
end Hide
namespace PrivacyGame
open PrunedLedger Hide
variable {U N Q : Nat} {Z : Bool → Nat}
/-- the game lies between the two plays of its side, and the plays of the two sides are close -/
theorem between (hN : 0 < N) (p : Bool → Bool → Play Tag) (g : (K Tag Nat → Nat) → Bool → Bool)
    (r : ∀ ω s t, (p s t).run ω = g ω s ∨ (p s t).run ω = t) (w : ∀ ω (t : Bool → Bool), ∃ 𝓑 u, Bal N [] 𝓑 u ∧
      ∀ s b n, Fix ω [] [] n → UB N ω b (p s (t s)) [] [] n (u s b []))
    (h : ∀ s t, Upto N Q (Z s) (ideal (p s t) .init) fun _ => none) : ∃ l₀, ∀ l, l₀ ⊆ l →
    (∀ s t, pr N true (real (p s t)) (fun _ => none) = Ex N l fun ω => if (p s t).run ω then 1 else 0) ∧
    (∀ s, pr N true (real (p s false)) (fun _ => none) ≤ Ex N l fun ω => if g ω s then 1 else 0) ∧
    (∀ s, Ex N l (fun ω => if g ω s then 1 else 0) ≤ pr N true (real (p s true)) fun _ => none) ∧
    ∀ s, pr N true (real (p s true)) (fun _ => none) - pr N true (real (p (!s) false)) (fun _ => none) ≤
      2 * Q * Z s / N + 2 * Q * Z (!s) / N := by
  have cl : Closed (τ := Tag) .init := by simp [Closed, St.init]
  have two : ∀ s, pr N true (real (p s true)) (fun _ => none) - pr N true (real (p (!s) false)) (fun _ => none) ≤
      2 * Q * Z s / N + 2 * Q * Z (!s) / N := fun s => by
    have h0 := real_le' hN true _ (h s true) _ (List.subset_append_left _ ((ideal (p (!s) false) .init).supp N))
    have h1 := real_le' hN false _ (h (!s) false) _ (List.subset_append_right ((ideal (p s true) .init).supp N) _)
    have h2 := pr_add hN (real (p (!s) false)) (fun _ => none)
    have h3 := (Ex_add _ _ _).ge.trans ((Ex_mono' (g := fun _ => 1) hN ((ideal (p s true) .init).supp N ++
      (ideal (p (!s) false) .init).supp N) (f := fun ω => prg N true (ideal (p s true) .init) (Tω ω) +
        prg N false (ideal (p (!s) false) .init) (Tω ω)) fun ω _ => by
      obtain ⟨_, u, a, c⟩ := w ω (· == s)
      have c1 := ue_play hN _ _ _ _ _ iv_init cl (c s true _ (iv_init.fix cl))
      have c2 := ue_play hN _ _ _ _ _ iv_init cl (c (!s) false _ (iv_init.fix cl))
      have := a.two hN true []; have := a.sides true; have := a.sides false
      cases s <;> simp only [Bool.not_true, Bool.not_false, beq_self_eq_true, Bool.true_beq, Bool.false_beq] at * <;> linarith).trans
      (Ex_const hN _ 1).le)
    linarith
  refine ⟨[false, true].flatMap fun s => [false, true].flatMap fun t => (real (p s t)).supp N, fun l hl => ?_⟩
  have e := fun s t => Recursive.pr_play hN (p s t) l fun c m => hl (List.mem_flatMap.2 ⟨s, by cases s <;> simp,
    List.mem_flatMap.2 ⟨t, by cases t <;> simp, m⟩⟩)
  have lo := fun s => (e s false).trans_le (Ex_mono (g := fun ω => if g ω s then 1 else 0) l fun ω => by
    rcases r ω s false with h | h <;> rw [h]; split <;> split <;> simp_all)
  have up := fun s => (Ex_mono (f := fun ω => if g ω s then 1 else 0) l fun ω => by
    rcases r ω s true with h | h <;> rw [h]; split <;> simp).trans_eq (e s true).symm
  exact ⟨e, lo, up, two⟩
theorem close (hN : 0 < N) (p : Bool → Bool → Play Tag) (g : (K Tag Nat → Nat) → Bool → Bool)
    (r : ∀ ω s t, (p s t).run ω = g ω s ∨ (p s t).run ω = t) (w : ∀ ω (t : Bool → Bool), ∃ 𝓑 u, Bal N [] 𝓑 u ∧
      ∀ s b n, Fix ω [] [] n → UB N ω b (p s (t s)) [] [] n (u s b []))
    (h : ∀ s t, Upto N Q (Z s) (ideal (p s t) .init) fun _ => none) : ∃ l₀, ∀ l, l₀ ⊆ l →
    |Ex N l (fun ω => (if g ω false = false then 1 else 0) + if g ω true = true then 1 else 0) - 1| ≤
      2 * Q * (Z false + Z true) / N := by
  refine (between hN p g r w h).imp fun _ k l hl => ?_
  obtain ⟨-, lo, up, two⟩ := k l hl
  have s : Ex N l (fun ω => if g ω false = false then 1 else 0) + Ex N l (fun ω => if g ω false then 1 else 0) = 1 := by
    rw [← Ex_add]; refine Eq.trans ?_ (Ex_const hN l 1); congr 1; funext ω; cases g ω false <;> simp
  have := up false; have := up true; have := lo false; have := lo true; have := two false; have := two true
  have : (2 * Q * (Z false + Z true) / N : ℚ) = 2 * Q * Z false / N + 2 * Q * Z true / N := by ring
  simp only [Bool.not_true, Bool.not_false] at *
  rw [Ex_add, abs_le]; constructor <;> linarith
/-- if the lower play of side s never outputs true, the game seldom does -/
theorem seldom (hN : 0 < N) (p : Bool → Bool → Play Tag) (g : (K Tag Nat → Nat) → Bool → Bool)
    (r : ∀ ω s t, (p s t).run ω = g ω s ∨ (p s t).run ω = t) (w : ∀ ω (t : Bool → Bool), ∃ 𝓑 u, Bal N [] 𝓑 u ∧
      ∀ s b n, Fix ω [] [] n → UB N ω b (p s (t s)) [] [] n (u s b []))
    (h : ∀ s t, Upto N Q (Z s) (ideal (p s t) .init) fun _ => none) (s : Bool)
    (z : ∀ ω, (p s false).run ω = false) : ∃ l₀, ∀ l, l₀ ⊆ l →
    Ex N l (fun ω => if g ω s then 1 else 0) ≤ 4 * Q * (Z false + Z true) / N := by
  refine (between hN p g r w h).imp fun _ k l hl => ?_
  obtain ⟨e, lo, up, two⟩ := k l hl
  have z : pr N true (real (p s false)) (fun _ => none) = 0 := by
    rw [e]; refine Eq.trans ?_ (Ex_const hN l 0); congr 1; funext ω; simp [z ω]
  have := up false; have := up true; have := lo false; have := lo true; have := two false; have := two true
  have : (4 * Q * (Z false + Z true) / N : ℚ) = 2 * (2 * Q * Z false / N + 2 * Q * Z true / N) := by ring
  cases s <;> simp only [Bool.not_true, Bool.not_false] at * <;> linarith
theorem Recursive.passes_upto {P S R} (hP : P.Ok) (hS : S.Correct) (hL : P.L + 1 < 2 ^ P.d') (hN : 0 < N) (A : Adv (Recursive.sig U))
    (h : ∀ s t, Upto N Q (Z s) (ideal (Recursive.playT P S R s t A) .init) fun _ => none) : ∃ l₀, ∀ l, l₀ ⊆ l →
    advantage P.E P.M (Recursive.scheme P S R) (Recursive.X P R) N l A ≤ 2 * Q * (Z false + Z true) / N :=
  close hN (Recursive.playT P S R · · A) (play P.E P.M (Recursive.scheme P S R) (Recursive.X P R) · · A) (fun _ _ _ => Recursive.real_play hP hS hL A)
    (fun _ _ => Recursive.one_weight hP A) h
theorem Logged.passes_upto {P : Logged.Par} {E X'} (hP : P.Ok) (hN : 0 < N) (hX : Logged.Covers E P X') (A : Adv (Logged.sig U))
    (h : ∀ s t, Upto N Q (Z s) (ideal (Logged.playT P E s t X' A) .init) fun _ => none) : ∃ l₀, ∀ l, l₀ ⊆ l →
    advantage E P.M (Logged.scheme P) X' N l A ≤ 2 * Q * (Z false + Z true) / N :=
  close hN (Logged.playT P E · · X' A) (play E P.M (Logged.scheme P) X' · · A)
    (fun _ _ _ => Logged.real_play hP hX A) (fun _ _ => Logged.one_weight hP hX A) h
#print axioms Recursive.passes_upto
#print axioms Logged.passes_upto
end PrivacyGame
