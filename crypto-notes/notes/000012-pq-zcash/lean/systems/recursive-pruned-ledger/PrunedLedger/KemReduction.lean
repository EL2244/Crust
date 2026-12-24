import PrunedLedger.KemSteps
import Ledger.IdealToBound
import Mathlib.Data.List.ProdSigma
namespace PrunedLedger.MemoHops
open M Hide Function
variable {Q : M.Kem} {J : Nat → Nat → Nat} {N G n : Nat} {A : Prog G n}
theorem Ex_re {ι} [DecidableEq ι] (hN : 0 < N) {s : List ι} {i} (hi : i ∈ s) (f : (ι → Nat) → ℚ) :
    Ex N s f = Ex N s fun ω => avg N fun v => f (update ω i v) := by
  rw [Ex_front s i hi, Ex_front s i hi]; simp only [update_idem, avg_const hN, Ex_avg]
theorem one_nn {p} [Decidable p] : 0 ≤ one p := by unfold one; split <;> simp
theorem one_le {α} {p} [Decidable p] {q : α → Prop} [DecidablePred q] {l : List α} (h : p → ∃ x ∈ l, q x) :
    one p ≤ (l.map fun x => one (q x)).sum := by
  have nn : ∀ y ∈ l.map fun x => one (q x), 0 ≤ y := List.forall_mem_map.2 fun _ _ => one_nn
  unfold one; split
  · obtain ⟨x, m, e⟩ := h ‹_›; exact List.single_le_sum nn _ (List.mem_map.2 ⟨x, m, if_pos e⟩)
  · exact List.sum_nonneg nn
theorem Ex_sum {ι α} [DecidableEq ι] (hN : 0 < N) (s : List ι) (f : α → (ι → Nat) → ℚ) : ∀ l : List α,
    Ex N s (fun ω => (l.map (f · ω)).sum) = (l.map fun x => Ex N s (f x)).sum
  | [] => Ex_const hN s 0
  | x :: l => by simp only [List.map_cons, List.sum_cons, Ex_add, Ex_sum hN s f l]
theorem Ex_near {ι} [DecidableEq ι] (s : List ι) {a b : (ι → Nat) → Bool} {f} (h : ∀ ω, one (a ω ≠ b ω) ≤ f ω) :
    |Ex N s (fun ω => one (a ω)) - Ex N s fun ω => one (b ω)| ≤ Ex N s f := by
  have k : ∀ ω, one (a ω) ≤ one (b ω) + f ω ∧ one (b ω) ≤ one (a ω) + f ω := fun ω => by
    have := h ω; cases e : a ω <;> cases e' : b ω <;> simp [one, e, e'] at this ⊢ <;> try constructor <;> linarith
    all_goals assumption
  have x := Ex_mono (N := N) s fun ω => (k ω).1; have y := Ex_mono (N := N) s fun ω => (k ω).2
  rw [Ex_add] at x y; rw [abs_le]; constructor <;> linarith
theorem sum_le {α} {l : List α} {f : α → ℚ} {c} (h : ∀ x ∈ l, f x ≤ c) : (l.map f).sum ≤ l.length * c := by
  simpa using List.sum_le_card_nsmul (l.map f) c (List.forall_mem_map.2 h)
theorem mem_all (x : X G n) : x ∈ all G n := by obtain ⟨a, b⟩ := x; simp [all]
variable (hN : 0 < N) {s : List (Co G n)} (hs : ∀ c, (∀ m, c ≠ .own m) → c ∈ s)
include hN hs
theorem step1 : |Ex N s (fun ω => one (real Q A ω)) - Ex N s fun ω => one ((prog Q A ω 0).run (or1 Q ω))| ≤
    G * n * (δ1 Q N + G * δ2 Q N) := by
  let t := fun ω : Co G n → Nat => tbl Q ω (kes Q ω) 0
  refine (Ex_near s (f := fun ω => ((all G n).map fun x => one (valid Q ω x.1 (t ω x).1 ≠ some (t ω x).2) +
    ((List.finRange G).map fun i => one (i ≠ x.1 ∧ valid Q ω i (t ω x).1 ≠ none)).sum).sum) fun ω => ?_).trans ?_
  · refine (one_le (l := all G n) (q := fun x => valid Q ω x.1 (t ω x).1 ≠ some (t ω x).2 ∨
      ∃ i ∈ List.finRange G, i ≠ x.1 ∧ valid Q ω i (t ω x).1 ≠ none) fun h => ?_).trans (List.sum_le_sum fun x _ => ?_)
    · by_contra c; refine h (congrArg (D.run · _) (funext₂ fun i v => ?_))
      simp only [mem_all, true_and, not_exists, not_or, not_not, List.mem_finRange, not_and] at c
      simp only [or1, closed]; split
      swap; · rfl
      cases e : (List.finRange n).find? _ with
      | some j => have := List.find?_some e; rw [← of_decide_eq_true this]; exact (c (i, j)).1
      | none =>
        obtain ⟨x, rfl⟩ := ‹∃ _, _›
        exact (c x).2 i fun q => by subst q; simpa using List.find?_eq_none.1 e x.2
    · by_cases c : valid Q ω x.1 (t ω x).1 ≠ some (t ω x).2
      · rw [one, one, if_pos (.inl c), if_pos c]
        exact le_add_of_nonneg_right (List.sum_nonneg (List.forall_mem_map.2 fun _ _ => one_nn))
      · exact (one_le fun h => h.resolve_left c).trans (le_add_of_nonneg_left one_nn)
  rw [Ex_sum hN]
  refine (sum_le (c := δ1 Q N + G * δ2 Q N) fun x _ => ?_).trans (le_of_eq (by simp [all, List.length_product]))
  rw [Ex_add, Ex_sum hN]
  refine add_le_add (le_of_eq ?_) ((sum_le (c := δ2 Q N) fun i _ => ?_).trans (le_of_eq (by simp)))
  · rw [Ex_re hN (hs (.e x) nofun), Ex_re hN (hs (.g x.1) nofun), ← Ex_const hN s (δ1 Q N)]
    simp [t, tbl, kes, valid, δ1]
  by_cases e : i = x.1
  · simp only [e, one, ne_eq, not_true, false_and, if_false, Ex_const hN]
    exact le_trans (avg_const hN 0).ge (avg_mono fun _ _ => le_trans (avg_const hN 0).ge (avg_mono fun _ _ =>
      le_trans (avg_const hN 0).ge (avg_mono fun _ _ => one_nn)))
  · rw [Ex_re hN (hs (.g i) nofun), Ex_re hN (hs (.e x) nofun), Ex_re hN (hs (.g x.1) nofun), ← Ex_const hN s (δ2 Q N)]
    simp [t, tbl, kes, valid, δ2, e, Ne.symm e]
omit hN hs in
theorem bad_eq (ω : Co G n → Nat) (d : D G) (h : ∀ i, ∀ x ∈ d.bad Q ω i, ¬ x.2 (J (ω (.j i)) x.1)) : d.run (or1 Q ω) =
    d.run fun i c => (closed (tbl Q ω (kes Q ω) 0) i c).getD (some (decJ Q J (ω (.g i)) (ω (.j i)) c)) := by
  induction d with
  | ret => rfl
  | dec i c p k ih =>
    rw [D.run, D.run, ih _ fun i x m => h i x (List.mem_append_right _ m)]; congr 2
    have := h i (c, p)
    simp only [D.bad, or1, decJ, valid] at this ⊢
    cases e : closed _ i c; swap; · rfl
    cases e' : Q.dec _ c <;> simp_all [Option.filter]
omit hN hs in
theorem bad_upd (ω : Co G n → Nat) (i i' v) (d : D G) : d.bad Q (update ω (.j i') v) i = d.bad Q ω i := by
  induction d with
  | ret => rfl
  | dec i c p k ih => rw [D.bad, D.bad, ih]; rfl
theorem step2 : |Ex N s (fun ω => one ((prog Q A ω 0).run (or1 Q ω))) - Ex N s fun ω => one (game Q J A ω 0)| ≤
    ((List.finRange G).map fun i => Ex N s fun ω => prfR J N ((prog Q A ω 0).bad Q ω i)).sum := by
  refine (Ex_near s fun ω => one_le (l := List.finRange G) (q := fun i => ∃ x ∈ (prog Q A ω 0).bad Q ω i,
    x.2 (J (ω (.j i)) x.1)) fun h => ?_).trans (le_of_eq ?_)
  · by_contra c; exact h (bad_eq ω _ fun i x m q => c ⟨i, List.mem_finRange i, x, m, q⟩)
  rw [Ex_sum hN]; congr 2; funext i
  rw [Ex_re hN (hs (.j i) nofun)]; simp only [bad_upd, update_self]; rfl
omit hs in
theorem prfI_le (L : List (Nat × (Nat → Bool))) : prfI N L ≤ (L.map fun x => avg N fun v => one (x.2 v)).sum := by
  refine (Ex_mono _ fun φ => one_le id).trans (le_of_eq ?_)
  rw [Ex_sum hN]; refine congrArg _ (List.map_congr_left fun x m => ?_)
  rw [Ex_re hN (List.mem_map_of_mem m)]; simp only [update_self, Ex_const hN]
omit hN hs in
theorem red_run {ω : Co G n → Nat} {t : X G n → Nat × Nat} {x : X G n} {o} (d : D G) : (d.red Q J ω x.1 t).run (t x).1 o =
    d.run fun i c => (closed t i c).getD (some (if i = x.1 then o false c else decJ Q J (ω (.g i)) (ω (.j i)) c)) := by
  induction d with
  | ret => rfl
  | dec i c p k ih =>
    rw [D.red, D.run]
    cases e : closed t i c with
    | some a => exact ih _
    | none =>
      dsimp only; split
      · rw [CA.run, if_neg fun q => by simp [closed] at e; exact e x.1 x.2 q.symm]; exact ih _
      · exact ih _
omit hN hs in
theorem game_red {ω ω' : Co G n → Nat} {T x m o} (h : ∀ c ∉ [Co.g x.1, .j x.1, .e x, .u x, .f x], ω' c = ω c)
    (ho : o false = decJ Q J (ω' (.g x.1)) (ω' (.j x.1))) : let c := tbl Q ω' (kes Q ω') (fun _ => m) x
    game Q J A ω' (update (modes T) x m) = (red Q J A ω T x (kes Q ω' x.1) c.1 c.2).run c.1 o := by
  intro c
  have k : update (kes Q ω) x.1 (kes Q ω' x.1) = kes Q ω' := update_eq_iff.2 ⟨rfl, fun i e => by rw [kes, kes, h _ (by simp [e])]⟩
  have t : update (tbl Q ω (kes Q ω') (modes T)) x (c.1, c.2) = tbl Q ω' (kes Q ω') (update (modes T) x m) :=
    update_eq_iff.2 ⟨by simp [c, tbl], fun y e => by
      simp only [tbl, update_of_ne e]; rw [h _ (by simp [e]), h _ (by simp [e]), h _ (by simp [e])]⟩
  have := red_run (Q := Q) (J := J) (ω := ω) (t := tbl Q ω' (kes Q ω') (update (modes T) x m)) (x := x) (o := o)
  simp only [red, k, t, game, prog]
  rw [show c.1 = (tbl Q ω' (kes Q ω') (update (modes T) x m) x).1 by simp [c, tbl], this]
  congr 1
  · funext i v; split
    · subst i; rw [ho]
    · rw [h _ (by simp [*]), h _ (by simp [*])]
  · congr 1; funext v; exact h _ (by simp)
theorem is_ind (T x) (b : Bool) : Ex N s (fun ω => one (game Q J A ω (update (modes T) x b.toNat))) =
    Ex N s fun ω => ind Q J N b (red Q J A ω T x) := by
  rw [Ex_re hN (hs (.u x) nofun), Ex_re hN (hs (.e x) nofun), Ex_re hN (hs (.j x.1) nofun), Ex_re hN (hs (.g x.1) nofun)]
  congr 1; funext ω; unfold ind; congr 1; funext g; congr 1; funext j; congr 1; funext e; congr 1; funext u
  rw [game_red (ω := ω) (o := fun _ => decJ Q J g j) (fun c m => by simp at m; simp [m]) (by simp)]
  cases b <;> simp [tbl, kes]
theorem is_ano (T x) (b : Bool) : Ex N s (fun ω => one (game Q J A ω (update (modes T) x (b.toNat + 1)))) =
    Ex N s fun ω => ano Q J N b fun k _ c => red Q J A ω T x k c (ω (.u x)) := by
  rw [Ex_re hN (hs (.f x) nofun), Ex_re hN (hs (.e x) nofun), Ex_re hN (hs (.j x.1) nofun), Ex_re hN (hs (.g x.1) nofun)]
  congr 1; funext ω; unfold ano; congr 1; funext g; congr 1; funext j; congr 1; funext e; congr 1; funext f
  refine (avg_const hN _).symm.trans (congrArg _ (funext fun j' => ?_))
  rw [game_red (ω := ω) (o := fun w => if w then decJ Q J f j' else decJ Q J g j) (fun c m => by simp at m; simp [m]) (by simp)]
  cases b <;> simp [tbl, kes]
theorem step3 {a b : ℚ} : ∀ T : List (X G n), T.Nodup → (∀ x T', x :: T' <:+ T →
      |Ex N s (fun ω => ind Q J N false (red Q J A ω T' x)) - Ex N s fun ω => ind Q J N true (red Q J A ω T' x)| ≤ a ∧
      |Ex N s (fun ω => ano Q J N false fun k _ c => red Q J A ω T' x k c (ω (.u x))) -
        Ex N s fun ω => ano Q J N true fun k _ c => red Q J A ω T' x k c (ω (.u x))| ≤ b) →
    |Ex N s (fun ω => one (game Q J A ω 0)) - Ex N s fun ω => one (game Q J A ω (modes T))| ≤ T.length * (a + b)
  | [], _, _ => by rw [show modes ([] : List (X G n)) = 0 from rfl]; simp
  | x :: T, d, h => by
    have i := step3 T (List.nodup_cons.1 d).2 fun y T' q => h y T' (q.trans (List.suffix_cons ..))
    obtain ⟨p, q⟩ := h x T List.suffix_rfl
    rw [← is_ind hN hs, ← is_ind hN hs] at p; rw [← is_ano hN hs, ← is_ano hN hs] at q
    rw [show update (modes T) x false.toNat = modes T from update_eq_self_iff.2 (if_neg (List.nodup_cons.1 d).1).symm] at p
    rw [show update (modes T) x (true.toNat + 1) = modes (x :: T) from
      update_eq_iff.2 ⟨by simp [modes], fun y e => by simp [modes, e]⟩] at q
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.zero_add, abs_le, List.length_cons] at *
    push_cast; constructor <;> linarith
end PrunedLedger.MemoHops
