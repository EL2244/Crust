import PrunedLedger.PaymentPads
import PrunedLedger.KemReduction
namespace PrunedLedger.MemoHops
open M Hide Function
variable {N w : Nat} {b : Bool} {Q : M.Kem}
def Cov (N : Nat) (T : Call → Option Nat) (L : List Nat) : Prop := ∀ c v, T c = some v → v < N ∧ c.2 ⊆ L
theorem Cov.upd {T L c v} (h : Cov N T L) (l : v < N) : Cov N (update T c (some v)) (c.2 ++ L) := fun d u e => by
  by_cases q : d = c
  · subst q; simp at e; exact ⟨e ▸ l, List.subset_append_left ..⟩
  · rw [update_of_ne q] at e; exact (h d u e).imp_right fun s _ m => List.mem_append_right _ (s m)
theorem Cov.app {T L} (h : Cov N T L) (a) : Cov N T (a ++ L) :=
  fun d u e => (h d u e).imp_right fun s _ m => List.mem_append_right _ (s m)
theorem Pg.range (hN : 0 < N) (p : Pg) : ∀ T, 0 ≤ p.pr N b T ∧ p.pr N b T ≤ 1 := by
  have a : ∀ f : Nat → ℚ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) → 0 ≤ avg N f ∧ avg N f ≤ 1 := fun f h =>
    ⟨(avg_const hN 0).ge.trans (avg_mono fun v _ => (h v).1), (avg_mono fun v _ => (h v).2).trans (avg_const hN 1).le⟩
  induction p with
  | ret => intro T; simp only [Pg.pr, one]; split <;> simp
  | coin k ih => exact fun T => a _ fun v => ih v T
  | ask c k ih => intro T; rw [Pg.pr]; split; exacts [ih _ _, a _ fun v => ih v _]
theorem avg_xor {m} (h : m < 2 ^ w) (f : Nat → ℚ) : avg (2 ^ w) (fun v => f (m ^^^ v)) = avg (2 ^ w) f := by
  have x : ∀ v, m ^^^ (m ^^^ v) = v := fun v => by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have y : ∀ v ∈ Finset.range (2 ^ w), m ^^^ v ∈ Finset.range (2 ^ w) := fun v q =>
    Finset.mem_range.2 (Nat.xor_lt_two_pow h (Finset.mem_range.1 q))
  unfold avg; congr 1
  exact Finset.sum_nbij' (m ^^^ ·) (m ^^^ ·) y y (fun v _ => x v) (fun v _ => x v) fun _ _ => rfl
theorem pt_mem (s y) : s ∈ (pt s y).2 := by simp [pt, gc]
theorem pt_inj {s y y'} (e : pt s y = pt s y') : y = y' := by
  obtain ⟨i, a⟩ := y; obtain ⟨j, c⟩ := y'
  simp only [pt, gc, Prod.mk.injEq, true_and, List.cons.injEq] at e
  obtain ⟨rfl, e⟩ := e
  have l := congrArg List.length e
  obtain ⟨x, y⟩ := List.append_inj e (by simp at l ⊢; omega)
  rw [← List.take_append_drop (pos i) a, x, (List.cons.inj y).2, List.take_append_drop]
/-- Ts s is the table of the real game under key s -/
theorem fresh0 (p : R) : ∀ (T : Call → Option Nat) (Ts : Nat → Call → Option Nat) (L : List Nat) u q, p.Wr (2 ^ w) q →
    Cov (2 ^ w) T L → (∀ s ∉ L, (∀ c, s ∉ c.2 → Ts s c = T c) ∧ ∀ y ∉ u, Ts s (pt s y) = none) →
    (p.idl b u).pr (2 ^ w) b T ≤ avg (2 ^ w) (fun s => if s ∈ L then 1 else (p.real s).pr (2 ^ w) b (Ts s)) + q / (2 ^ w : Nat) := by
  have hN : 0 < 2 ^ w := by positivity
  have up : ∀ {f : Nat → ℚ} {g : Nat → Nat → ℚ} {h : Nat → ℚ} {c : ℚ}, (∀ v < 2 ^ w, f v ≤ avg (2 ^ w) (g v) + c) →
      (∀ s, avg (2 ^ w) (g · s) ≤ h s) → avg (2 ^ w) f ≤ avg (2 ^ w) h + c := fun a e =>
    (avg_mono a).trans (by rw [avg_add, avg_const hN, avg_comm]; exact add_le_add_left (avg_mono fun s _ => e s) _)
  induction p with
  | ret a =>
    intro T Ts L u q _ _ _
    refine le_add_of_le_of_nonneg ((avg_const hN _).ge.trans (avg_mono fun s _ => ?_)) (by positivity)
    split; exacts [(Pg.range hN _ _).2, le_rfl]
  | coin k ih =>
    intro T Ts L u q wr cv h
    refine up (fun v l => ih v T Ts L u q (wr v l) cv h) fun s => ?_
    split; exacts [(avg_const hN _).le, le_rfl]
  | hon y m k ih =>
    intro T Ts L u q wr cv h
    rw [R.idl]; split
    · refine le_add_of_le_of_nonneg ((avg_const hN _).ge.trans (avg_mono fun s _ => ?_)) (by positivity)
      split; exacts [(Pg.range hN _ _).2, le_trans (by cases b <;> simp [Pg.pr, one]) (Pg.range hN _ _).1]
    rw [Pg.pr, ← avg_xor wr.1]
    refine up (fun v l => ih _ T (fun s => update (Ts s) (pt s y) (some v)) L _ q (wr.2 _ (Nat.xor_lt_two_pow wr.1 l)) cv
      fun s n => ⟨fun c x => (update_of_ne (fun e : c = pt s y => x (e ▸ pt_mem s y)) ..).trans ((h s n).1 c x), fun z x =>
        (update_of_ne (fun e : pt s z = pt s y => x (pt_inj e ▸ .head _)) ..).trans ((h s n).2 z fun e => x (.tail _ e))⟩) fun s => ?_
    split; · exact (avg_const hN _).le
    rw [R.real, Pg.pr, (h s ‹_›).2 y ‹_›]
  | ask c k ih =>
    intro T Ts L u q wr cv h
    have cut : ∀ x : ℚ, x ≤ avg (2 ^ w) (fun s => if s ∈ c.2 ++ L then 1 else ((R.ask c k).real s).pr (2 ^ w) b (Ts s)) +
        (q - c.2.length : Nat) / (2 ^ w : Nat) → x ≤ avg (2 ^ w) (fun s => if s ∈ L then 1 else
          ((R.ask c k).real s).pr (2 ^ w) b (Ts s)) + q / (2 ^ w : Nat) := fun x e => by
      have a := (avg_mem (N := 2 ^ w) c.2.toFinset).trans (div_le_div_of_nonneg_right
        (Nat.cast_le.2 c.2.toFinset_card_le) (by positivity))
      rw [Nat.cast_sub wr.1, sub_div] at e
      have := avg_mono (N := 2 ^ w) (f := fun s => if s ∈ c.2 ++ L then 1 else ((R.ask c k).real s).pr (2 ^ w) b (Ts s))
        (g := fun s => (if s ∈ L then 1 else ((R.ask c k).real s).pr (2 ^ w) b (Ts s)) + if s ∈ c.2.toFinset then 1 else 0)
        fun s _ => by by_cases x : s ∈ c.2 <;> by_cases y : s ∈ L <;> simp [x, y, (Pg.range hN _ _).1]
      rw [avg_add] at this; linarith
    have h' := fun s (n : s ∉ c.2 ++ L) => And.intro (mt (List.mem_append_left _) n) (h s (mt (List.mem_append_right _) n))
    refine cut _ ?_
    rw [R.idl, Pg.pr]
    cases e : T c with
    | some v =>
      refine (ih v T Ts _ u _ (wr.2 v (cv c v e).1) (cv.app _) fun s n => (h' s n).2).trans
        (add_le_add_left (avg_mono fun s _ => ?_) _)
      split; · rfl
      rw [R.real, Pg.pr, (h' s ‹_›).2.1 c (h' s ‹_›).1, e]
    | none =>
      refine up (fun v l => ih v _ (fun s => update (Ts s) c (some v)) _ u _ (wr.2 v l) (cv.upd l) fun s n =>
        ⟨fun d x => ?_, fun z x => (update_of_ne (fun e : pt s z = c => (h' s n).1 (e ▸ pt_mem s z)) ..).trans ((h' s n).2.2 z x)⟩) fun s => ?_
      · simp only [update_apply, (h' s n).2.1 d x]
      split; · exact (avg_const hN _).le
      rw [R.real, Pg.pr, (h' s ‹_›).2.1 c (h' s ‹_›).1, e]
/-- on tables of at most t words, p gives b as often as p', less ε -/
def Ge (N : Nat) (b : Bool) (ε : ℚ) (t : Nat) (p p' : Pg) : Prop :=
  ∀ T L, Cov N T L → L.length ≤ t → p'.pr N b T ≤ p.pr N b T + ε
theorem fresh (p : R) {q t Z} (wr : p.Wr (2 ^ w) q) (le : t + q ≤ Z) :
    Ge (2 ^ w) b (Z / (2 ^ w : Nat)) t (.coin p.real) (p.idl b []) := fun T L cv l => by
  have hN : 0 < 2 ^ w := by positivity
  have a := fresh0 (b := b) p T (fun _ => T) L [] q wr cv fun s n => ⟨fun _ _ => rfl, fun y _ =>
    Option.eq_none_iff_forall_ne_some.2 fun v e => n ((cv _ v e).2 (pt_mem s y))⟩
  have c := (avg_mem (N := 2 ^ w) L.toFinset).trans (div_le_div_of_nonneg_right
    (Nat.cast_le.2 (L.toFinset_card_le.trans l)) (by positivity))
  have := avg_mono (N := 2 ^ w) (f := fun s => if s ∈ L then 1 else (p.real s).pr (2 ^ w) b T)
    (g := fun s => (p.real s).pr (2 ^ w) b T + if s ∈ L.toFinset then 1 else 0)
    fun s _ => by by_cases y : s ∈ L <;> simp [y, (Pg.range hN _ _).1]
  have d : ((t + q : Nat) : ℚ) / (2 ^ w : Nat) ≤ Z / (2 ^ w : Nat) := div_le_div_of_nonneg_right (Nat.cast_le.2 le) (by positivity)
  rw [avg_add] at this; rw [Nat.cast_add, add_div] at d; rw [Pg.pr]; linarith
variable {ε ε' : ℚ} {t : Nat}
theorem Ge.trans {p p' p''} (x : Ge N b ε t p p') (y : Ge N b ε' t p' p'') : Ge N b (ε + ε') t p p'' :=
  fun T L c l => by have := x T L c l; have := y T L c l; linarith
theorem Ge.coin {k k'} (h : ∀ v < 2 ^ w, Ge (2 ^ w) b ε t (k v) (k' v)) : Ge (2 ^ w) b ε t (.coin k) (.coin k') :=
  fun T L c l => (avg_mono fun v x => h v x T L c l).trans (by rw [avg_add, avg_const (by positivity)]; rfl)
theorem Ge.ask {c : Call} {k k'} (h : ∀ v < 2 ^ w, Ge (2 ^ w) b ε (t + c.2.length) (k v) (k' v)) :
    Ge (2 ^ w) b ε t (.ask c k) (.ask c k') := fun T L cv l => by
  simp only [Pg.pr]
  cases e : T c with
  | some v => exact h v (cv c v e).1 T L cv (by omega)
  | none =>
    exact (avg_mono fun v x => h v x _ _ (cv.upd x) (by simp; omega)).trans (by rw [avg_add, avg_const (by positivity)])
theorem Ge.ite {c} [Decidable c] {r p p'} (e : 0 ≤ ε) (h : Ge N b ε t p p') :
    Ge N b ε t (if c then r else p) (if c then r else p') := by
  split; exacts [fun _ _ _ _ => le_add_of_nonneg_right e, h]
def Pg.lift : Pg → R | .ret b => .ret b | .ask c k => .ask c fun v => (k v).lift | .coin k => .coin fun v => (k v).lift
@[simp] theorem lift_real (s) (p : Pg) : p.lift.real s = p := by induction p <;> simp [Pg.lift, R.real, *]
@[simp] theorem lift_idl (u) (p : Pg) : p.lift.idl b u = p := by induction p <;> simp [Pg.lift, R.idl, *]
theorem R.Wr.mono {p : R} : ∀ {q q'}, p.Wr N q → q ≤ q' → p.Wr N q' := by
  induction p with
  | ret => exact fun _ _ => trivial
  | coin k ih => exact fun h l v x => ih v (h v x) l
  | hon y m k ih => exact fun h l => ⟨h.1, fun v x => ih v (h.2 v x) l⟩
  | ask c k ih => exact fun h l => ⟨h.1.trans l, fun v x => ih v (h.2 v x) (by omega)⟩
theorem R.Wr.idl {p : R} : ∀ {q u}, p.Wr N q → (p.idl b u).lift.Wr N q := by
  induction p with
  | ret => exact fun _ => trivial
  | coin k ih => exact fun h v x => ih v (h v x)
  | hon y m k ih => intro q u h; rw [R.idl]; split; exacts [trivial, fun v x => ih v (h.2 v x)]
  | ask c k ih => exact fun h => ⟨h.1, fun v x => ih v (h.2 v x)⟩
end PrunedLedger.MemoHops
