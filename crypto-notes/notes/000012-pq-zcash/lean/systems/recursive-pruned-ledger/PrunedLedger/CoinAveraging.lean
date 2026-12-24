import PrunedLedger.KemHops
namespace PrunedLedger.MemoHops
open M Hide Function
variable {Q : M.Kem} {J : Nat → Nat → Nat} {N G Z : Nat} {b : Bool} {ε δ : ℚ} {T : Call → Option Nat} {L : List Nat} (hN : 0 < N)
include hN
theorem drop (c) (p : Pg) : ∀ T, T c = none → p.pr N b T = avg N fun v => p.pr N b (update T c (some v)) := by
  induction p with
  | ret => intro T _; exact (avg_const hN _).symm
  | coin k ih => intro T h; simp only [Pg.pr]; rw [avg_comm]; exact avg_congr fun v _ => ih v T h
  | ask d k ih =>
    intro T h
    by_cases e : d = c
    · subst e; simp only [Pg.pr, h, update_self]
    simp only [Pg.pr, update_of_ne e]
    cases T d with
    | some v => exact ih v T h
    | none =>
      simp only []; rw [avg_comm]
      exact avg_congr fun v _ => by rw [ih v _ ((update_of_ne (Ne.symm e) ..).trans h)]; simp only [update_comm e]
theorem avg_up {f g : Nat → ℚ} (h : ∀ v < N, f v ≤ g v + ε) : avg N f ≤ avg N g + ε :=
  (avg_mono h).trans (by rw [avg_add, avg_const hN])
theorem avg_off {f g : Nat → Pg} {t : Nat → Call → Option Nat} (B : Nat → Prop) [DecidablePred B] (e : 0 ≤ ε)
    (d : avg N (fun v => one (B v)) ≤ δ) (h : ∀ v < N, ¬ B v → (f v).pr N b (t v) ≤ (g v).pr N b (t v) + ε) :
    avg N (fun v => (f v).pr N b (t v)) ≤ avg N (fun v => (g v).pr N b (t v)) + (ε + δ) := by
  have := avg_up (ε := ε) hN (g := fun v => (g v).pr N b (t v) + one (B v)) fun v l => show (f v).pr N b (t v) ≤ _ by
    have := Pg.range (b := b) hN (f v) (t v); have := Pg.range (b := b) hN (g v) (t v)
    unfold one; split; · linarith
    have := h v l ‹_›; linarith
  rw [avg_add] at this; linarith
omit hN in
theorem in_le (l : L.length ≤ Z) : avg N (fun v => one (v ∈ L)) ≤ Z / N := by
  simpa [one] using (avg_mem (N := N) L.toFinset).trans (div_le_div_of_nonneg_right
    (Nat.cast_le.2 (L.toFinset_card_le.trans l)) (by positivity))
theorem ask_any {c : Call} {p : Pg} {k : Nat → Pg} (cv : Cov N T L) (h : ∀ v T, Cov N T (c.2 ++ L) → p.pr N b T ≤ (k v).pr N b T + ε) :
    p.pr N b T ≤ (Pg.ask c k).pr N b T + ε := by
  rw [Pg.pr]
  cases e : T c with
  | some v => exact h v T (cv.app _)
  | none => rw [drop hN c p T e]; exact avg_up hN fun v l => h v _ (cv.upd l)
theorem ask_new {c : Call} {p : Pg} {k : Nat → Pg} {s} (cv : Cov N T L) (m : s ∈ c.2) (n : s ∉ L) (e : 0 ≤ ε) (l : (c.2 ++ L).length ≤ Z)
    (h : ∀ v T, v ∉ c.2 ++ L → Cov N T (c.2 ++ L) → p.pr N b T ≤ (k v).pr N b T + ε) :
    p.pr N b T ≤ (Pg.ask c k).pr N b T + (ε + Z / N) := by
  have q : T c = none := Option.eq_none_iff_forall_ne_some.2 fun v e => n ((cv _ v e).2 m)
  rw [Pg.pr, q, drop hN c p T q]; exact avg_off hN _ e (in_le l) fun v x y => h v _ y (cv.upd x)
theorem coin_off {f g : Nat → Pg} (B : Nat → Prop) [DecidablePred B] (e : 0 ≤ ε)
    (d : avg N (fun v => one (B v)) ≤ δ) (h : ∀ v < N, ¬ B v → (f v).pr N b T ≤ (g v).pr N b T + ε) :
    (Pg.coin f).pr N b T ≤ (Pg.coin g).pr N b T + (ε + δ) := avg_off (t := fun _ => T) hN B e d h
theorem coin_up {f g : Nat → Pg} (h : ∀ v, (f v).pr N b T ≤ (g v).pr N b T + ε) :
    (Pg.coin f).pr N b T ≤ (Pg.coin g).pr N b T + ε := avg_up hN fun v _ => h v
theorem coin_swap {f g : Nat → Nat → Pg} (h : ∀ v, (Pg.coin (f · v)).pr N b T ≤ (Pg.coin (g · v)).pr N b T + ε) :
    (Pg.coin fun u => .coin (f u)).pr N b T ≤ (Pg.coin fun u => .coin (g u)).pr N b T + ε := by
  simp only [Pg.pr] at *; rw [avg_comm, avg_comm fun u v => (g u v).pr N b T]; exact avg_up hN fun v _ => h v
theorem avg_list {α} (f : α → Nat → ℚ) : ∀ l : List α, avg N (fun v => (l.map (f · v)).sum) = (l.map fun x => avg N (f x)).sum
  | [] => avg_const hN 0
  | x :: l => by simp only [List.map_cons, List.sum_cons, avg_add, avg_list f l]
theorem pure_le (hδ : ∀ g c, avg N (fun e => one (c = (Q.enc (Q.gen g).1 e).1)) ≤ δ) {U} (A : E) : ∀ F, A.Once U F → ∀ n q T L u,
    (∀ a i p x, (64 * a + 56, [i, p, x]) ∈ u → x ∈ F) → A.Wr N n q →
    Cov N T L → (∀ y ∈ u, y.2 ⊆ L) → L.length + q ≤ Z →
    (A.pure Q).pr N b T ≤ ((A.fill Q).idl b u).pr N b T + n * (4 * (Z / N) + Z * δ) := by
  have h0 : 0 ≤ δ := ((avg_const hN 0).ge.trans (avg_mono fun _ _ => one_nn)).trans (hδ 0 0)
  induction A with
  | ret => intros; exact le_add_of_nonneg_right (by positivity)
  | coin k ih => exact fun F g n q T L u f h c s l => avg_up hN fun v _ => ih v F (g v) n q T L u f (h v) c s l
  | ask c k ih =>
    intro F g n q T L u f h cv s l
    have := fun v T cv => ih v F (g v) n _ T (c.2 ++ L) u f (h.2 v) cv (fun y m _ x => List.mem_append_right _ (s y m x))
      (by have := h.1; simp; omega)
    simp only [E.pure, E.fill, R.idl, Pg.pr]
    cases T c with
    | some v => exact this v T (cv.app _)
    | none => exact avg_up hN fun v l => this v _ (cv.upd l)
  | field a par A m k ih =>
    intro F g n q T L u f h cv s l
    have nu : ∀ i, (64 * a + 56, [i, par, A]) ∉ u := fun i m => g.2.1 (f _ _ _ _ m)
    simp only [E.pure, E.fill, R.idl]
    iterate 4 (rw [if_neg (by simp [nu])]; refine coin_up hN fun _ => ?_)
    refine ih _ _ (g.2.2 _) n _ T _ _ (fun _ _ _ _ m => ?_) (h.2.2 _) (cv.app [0, 1, 2, 3, par, A]) ?_ (by have := h.2.1; simp; omega)
    · simp only [List.mem_cons, Prod.mk.injEq, List.cons.injEq] at m ⊢
      rcases m with m | m | m | m | m; exacts [.inl m.2.2.2.1, .inl m.2.2.2.1, .inl m.2.2.2.1, .inl m.2.2.2.1, .inr (f _ _ _ _ m)]
    simp only [List.forall_mem_cons]
    exact ⟨by simp, by simp, by simp, by simp, fun y m _ x => by simp [s y m x]⟩
  | pay y sa he hr fp ψ pl k ih =>
    intro F g n q T L u fu ⟨_, n1, l, h⟩ cv s le
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show ((n + 1 : Nat) * (4 * (Z / N) + Z * δ) : ℚ) = n * (4 * (Z / N) + Z * δ) + Z / N + Z * δ + Z / N + Z / N + Z / N by
      push_cast; ring]
    simp only [E.pure, E.fill, R.idl]
    refine ask_any hN cv fun _ T cv => coin_off hN _ (by positivity) (in_le (L := (gc 10 [y.text]).2 ++ L) (by simp [gc]; omega))
      fun rcm _ x => ask_new hN cv (.head _) x (by positivity) (by simp [gc]; omega) fun κ T x cv =>
      ask_new hN cv (.head _) x (by positivity) (by simp [gc]; omega) fun cm T x cv => ?_
    rw [if_neg fun m => x (by simp [s _ m (.tail _ (.head _))])]
    generalize hL : (Tag.cm, [κ, ψ, y.v]).2 ++ _ = L' at cv
    have l' : L'.length = L.length + 7 ∧ L ⊆ L' := by subst hL; exact ⟨by simp [gc], fun _ m => by simp [m]⟩
    refine coin_swap hN fun f => coin_off hN (fun e => (Q.enc (Q.gen f).1 e).1 ∈ L') (by positivity) ?_
      fun e _ x => ask_new hN cv (.tail _ (.head _)) x (by positivity) (by simp [gc]; omega) fun hc T x cv => ?_
    · refine (avg_mono fun e _ => one_le (q := (· = (Q.enc (Q.gen f).1 e).1)) fun m => ⟨_, m, rfl⟩).trans ?_
      rw [avg_list hN]
      exact (sum_le fun c _ => hδ f c).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) h0)
    have nu : ∀ i a t, (i, a :: hc :: t) ∉ u := fun i a t m => x (List.mem_append_right _ (l'.2 (s _ m (.tail _ (.head _)))))
    rw [if_neg (by simp [nu])]; refine coin_up hN fun _ => ?_
    rw [if_neg (by simp [nu])]
    iterate 9 refine coin_up hN fun _ => ?_
    refine ih _ _ F (g.2 _ _) n _ T _ _ (fun a _ _ _ m => fu a _ _ _ (by
      simpa [show ∀ i < 56, 64 * a + 56 ≠ 64 * sa + i by omega] using m)) (h _ _) (cv.app [0, hc, cm, fp, pl]) ?_ (by simp [gc]; omega)
    simp only [List.forall_mem_cons]
    exact ⟨by simp, by simp, by simp, fun y m _ x => by simp [l'.2 (s y m x)]⟩
theorem Pg.sum (p : Pg) : ∀ T, p.pr N true T + p.pr N false T = 1 := by
  induction p with
  | ret a => intro T; cases a <;> simp [Pg.pr, one]
  | coin k ih => intro T; simp only [Pg.pr, ← avg_add, ih, avg_const hN]
  | ask c k ih => intro T; simp only [Pg.pr]; cases T c; simp only [← avg_add, ih, avg_const hN]; exact ih _ _
omit hN in
theorem memo {w n q d : Nat} {A : (Fin G → Nat) → E2 G} {s : List (Co G 0)} (hs : ∀ c, (∀ m, c ≠ .own m) → c ∈ s)
    (wr : ∀ ke, (A ke).Wr (2 ^ w) n q d) {U} (oc : ∀ ω, (world Q J A ω).Once U []) (hδ : ∀ g c, avg (2 ^ w) (fun e => one (c = (Q.enc (Q.gen g).1 e).1)) ≤ δ) {εi εa : ℚ}
    (h : ∀ x T, x :: T <:+ List.finRange G ×ˢ List.range n →
      |Ex (2 ^ w) s (fun ω => ind' Q J (2 ^ w) b false (red' Q J b A ω T x)) -
        Ex (2 ^ w) s fun ω => ind' Q J (2 ^ w) b true (red' Q J b A ω T x)| ≤ εi ∧
      |Ex (2 ^ w) s (fun ω => ano' Q J (2 ^ w) b false fun k _ c => .coin (red' Q J b A ω T x k c)) -
        Ex (2 ^ w) s fun ω => ano' Q J (2 ^ w) b true fun k _ c => .coin (red' Q J b A ω T x k c)| ≤ εa) :
    Ex (2 ^ w) s (fun ω => ((world Q J A ω).pure Q).pr (2 ^ w) b fun _ => none) ≤
      Ex (2 ^ w) s (fun ω => Ex (2 ^ w) (List.range (2 * U)) fun σ => (((world Q J A ω).code Q false).many σ).pr (2 ^ w) b fun _ => none) +
      ((8 * n + 2 * U) * (q / (2 ^ w : Nat)) + n * q * δ + G * n * (εi + εa + 2 * d * δ)) := by
  have hN : 0 < 2 ^ w := by positivity
  have br := fun m md ke o => bridge (Q := Q) (b := b) (ke := ke) (o := o) (md := md) m (A ke) n q d [] 0 [] (wr ke)
  have c := hops hN hs hδ (fun ke => (br true 0 ke 0).2.1) (List.finRange G ×ˢ List.range n)
    ((List.nodup_finRange G).product List.nodup_range) h
  have x := Ex_mono (N := 2 ^ w) s (g := fun ω => Vv Q J (2 ^ w) b A (fun y => if y ∈ List.finRange G ×ˢ List.range n then 2 else 0) ω +
      (4 * n * (q / (2 ^ w : Nat)) + n * (4 * (q / (2 ^ w : Nat)) + q * δ))) fun ω =>
      show ((world Q J A ω).pure Q).pr (2 ^ w) b (fun _ => none) ≤ _ by
    have a := pure_le (b := b) (Z := q) hN hδ (world Q J A ω) [] (oc ω) n q (fun _ => none) [] [] nofun (br true 0 _ _).1 nofun nofun (by simp)
    have c := filler (Q := Q) (b := b) (Z := q) (world Q J A ω) n q 0 [] (br true 0 _ _).1 (by omega) (fun _ => none) [] nofun le_rfl
    rw [Vv, ← (br true _ _ _).2.2 fun i j t => by simpa using t]; rw [world] at *; linarith
  have y := Ex_mono (N := 2 ^ w) s (f := Vv Q J (2 ^ w) b A fun _ => 0) (g := fun ω =>
      Ex (2 ^ w) (List.range (2 * U)) (fun σ => (((world Q J A ω).code Q false).many σ).pr (2 ^ w) b fun _ => none) +
        (2 * U : Nat) * (q / (2 ^ w : Nat))) fun ω => by
    rw [Vv, ← (br false _ _ _).2.2 fun i j t => rfl]
    exact many _ ((br true 0 _ _).1.w2 (oc ω))
  rw [Ex_add, Ex_const hN] at x y
  simp only [List.length_product, List.length_finRange, List.length_range, Nat.cast_mul, Nat.cast_ofNat] at c y
  linarith
end PrunedLedger.MemoHops
