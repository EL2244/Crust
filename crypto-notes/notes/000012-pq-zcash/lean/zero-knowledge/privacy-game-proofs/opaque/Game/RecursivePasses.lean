import Game.RecursiveOneWeight
import Game.RecursiveRealGame
import Ledger.IdealToBound
/-! # The recursive design: the P-IND bound for classical calls under further clauses -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
variable {P : Params} {S : PrunedLedger.Scheme Nat} {R : Pubr} {U N Q : Nat} {Z : Bool → Nat}
theorem pr_play (hN : 0 < N) (p : Play Tag) (l) (hs : (real p).supp N ⊆ l) :
    pr N true (real p) (fun _ => none) = Ex N l fun ω => if p.run ω then 1 else 0 := by
  rw [pr_eager hN true _ (real_run (fun _ => 0) _).2 _ l (by simp) fun c hc _ => hs hc]
  simp only [Option.getD_none, (real_run _ _).1]; rfl
/-- the real game lies between the plays that stop with 0 and with 1, and these are close across the sides -/
theorem sandwich (hP : P.Ok) (hS : S.Correct) (hL : P.L + 1 < 2 ^ P.d') (hN : 0 < N) (A : Adv (sig U))
    (hb : ∀ s t, Bounded N Q (Z s) (ideal (playT P S R s t A) .init) fun _ => none)
    (hc : ∀ s t, Counted N Q (ideal (playT P S R s t A) .init) fun _ => none) : ∃ l₀, ∀ l, l₀ ⊆ l →
    let g := fun s => Ex N l fun ω => if play P.E P.M (scheme P S R) (X P R) ω s A then 1 else 0
    let p := fun s t => pr N true (real (playT P S R s t A)) fun _ => none
    (∀ s, p s false ≤ g s) ∧ (∀ s, g s ≤ p s true) ∧ ∀ s, p s true - p (!s) false ≤ 2 * Q * (Z false + Z true) / N := by
  refine ⟨[false, true].flatMap fun s => [false, true].flatMap fun t => (real (playT P S R s t A)).supp N, fun l hl => ?_⟩
  have e := fun s t => pr_play hN (playT P S R s t A) l fun c m => hl (List.mem_flatMap.2 ⟨s, by cases s <;> simp,
    List.mem_flatMap.2 ⟨t, by cases t <;> simp, m⟩⟩)
  refine ⟨fun s => (e s false).trans_le (Ex_mono l fun ω => ?_), fun s => (Ex_mono l fun ω => ?_).trans_eq (e s true).symm, ?_⟩
  · rcases real_play (ω := ω) (s := s) (t := false) (R := R) hP hS hL A with h | h <;> rw [h]; split <;> split <;> simp_all
  · rcases real_play (ω := ω) (s := s) (t := true) (R := R) hP hS hL A with h | h <;> rw [h]; split <;> simp
  rintro (_ | _)
  · exact two_sides hN _ _ (hb false true) (hc false true) (hb true false) (hc true false) fun ω _ =>
      let ⟨_, u, w, h⟩ := one_weight (ω := ω) (N := N) (S := S) (R := R) (t := (!·)) hP A
      ⟨_, _, fun n F => ⟨h false true n F, h true false n F⟩, by rw [w.sides]; exact w.two hN _ _⟩
  · rw [add_comm]
    exact two_sides hN _ _ (hb true true) (hc true true) (hb false false) (hc false false) fun ω _ =>
      let ⟨_, u, w, h⟩ := one_weight (ω := ω) (N := N) (S := S) (R := R) (t := id) hP A
      ⟨_, _, fun n F => ⟨h true true n F, h false false n F⟩, by rw [w.sides]; exact w.two hN _ _⟩
/-- Q bounds the words seen and Z s the nodes made secret in the play of side s -/
theorem passes (hP : P.Ok) (hS : S.Correct) (hL : P.L + 1 < 2 ^ P.d') (hN : 0 < N) (A : Adv (sig U))
    (hb : ∀ s t, Bounded N Q (Z s) (ideal (playT P S R s t A) .init) fun _ => none)
    (hc : ∀ s t, Counted N Q (ideal (playT P S R s t A) .init) fun _ => none) : ∃ l₀, ∀ l, l₀ ⊆ l →
    advantage P.E P.M (scheme P S R) (X P R) N l A ≤ 2 * Q * (Z false + Z true) / N := by
  refine (sandwich hP hS hL hN A hb hc).imp fun _ g l hl => ?_
  obtain ⟨lo, up, h⟩ := g l hl
  have s : Ex N l (fun ω => if play P.E P.M (scheme P S R) (X P R) ω false A = false then 1 else 0) +
      Ex N l (fun ω => if play P.E P.M (scheme P S R) (X P R) ω false A then 1 else 0) = 1 := by
    rw [← Ex_add]; refine Eq.trans ?_ (Ex_const hN l 1); congr 1; funext ω
    cases play P.E P.M (scheme P S R) (X P R) ω false A <;> simp
  have := up false; have := up true; have := lo false; have := lo true; have := h false; have := h true
  simp only [Bool.not_true, Bool.not_false] at *
  rw [advantage, Ex_add, abs_le]; constructor <;> linarith
/-- **The plain wallet** (no last epoch, lifts to the tip): the clauses are One owner, Ground and Age. -/
theorem plain (hP : P.Ok) (hS : S.Correct) (hL : P.L + 1 < 2 ^ P.d') (hN : 0 < N) (A : Adv (sig U))
    (h1 : R.last = fun _ => none) (h2 : R.grid = none)
    (hb : ∀ s t, Bounded N Q (Z s) (ideal (playT P S R s t A) .init) fun _ => none)
    (hc : ∀ s t, Counted N Q (ideal (playT P S R s t A) .init) fun _ => none) : ∃ l₀, ∀ l, l₀ ⊆ l →
    advantage P.E P.M (scheme P S R) (Xs P [0, 1, 2]) N l A ≤ 2 * Q * (Z false + Z true) / N := by
  have : ∀ (K : Book (sig U)) i, inTime P R K i = true := fun K i => by cases i <;> simp [inTime, h1]
  rw [← show X (U := U) P R = Xs P [0, 1, 2] from funext₂ fun C q => by cases q <;> simp [X, Xh, this, h2]]
  exact passes hP hS hL hN A hb hc
/-- if K is out of reach, Age refuses nothing -/
theorem ageless (h : P.C * 2 ^ P.d' ≤ P.K) : Xs (U := U) P [0, 1, 2] = Xs P [0, 1] := by
  have two : ∀ (K : Book (sig U)) p r, onPay P K p r 2 = true := fun _ _ _ => decide_eq_true (.inl h)
  funext C q; cases q <;> rw [Bool.eq_iff_iff] <;> simp [Xs, two]
/-- every adversary has some Q and Z -/
theorem counters (p : O Tag) : ∀ T, ∃ Q, ∀ Q' ≥ Q, Bounded N Q' Q' p T ∧ Counted N Q' p T := by
  have all : ∀ {f : Nat → Nat → Prop}, (∀ v, ∃ Q, ∀ Q' ≥ Q, f v Q') → ∃ Q, ∀ Q' ≥ Q, ∀ v < N, f v Q' := fun h => by
    choose g h using h
    exact ⟨(Finset.range N).sup g, fun Q' l v m => h v Q' ((Finset.le_sup (Finset.mem_range.2 m)).trans l)⟩
  induction p with
  | ret => exact fun _ => ⟨0, fun _ _ => ⟨trivial, trivial⟩⟩
  | ask c k ih =>
    intro T; simp only [Bounded, Counted]; cases T c
    · simpa only [← forall_and] using all fun v => ih v _
    · exact ih _ T
  | coin k ih => intro T; simpa only [Bounded, Counted, ← forall_and] using all fun v => ih v T
  | note q z k ih =>
    exact fun T => let ⟨Q, h⟩ := ih T; ⟨Q + q + z, fun Q' l => (h Q' (by omega)).imp_left fun b => ⟨by omega, by omega, b⟩⟩
  | flag _ q k ih => exact fun T => let ⟨Q, h⟩ := ih T; ⟨Q + q, fun Q' l => (h Q' (by omega)).imp_right fun b => ⟨by omega, b⟩⟩
#print axioms passes
#print axioms plain
end PrivacyGame.Recursive
