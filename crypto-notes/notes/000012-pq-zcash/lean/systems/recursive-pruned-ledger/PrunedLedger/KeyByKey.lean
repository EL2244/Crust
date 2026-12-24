import PrunedLedger.TableLifts
namespace PrunedLedger.MemoHops
open M Hide Function
variable {w : Nat} {b : Bool} {Q : M.Kem}
theorem fresh' (p : R) {q t Z a p'} (wr : p.Wr (2 ^ w) q) (le : t + q ≤ Z) (e : ∀ s, a s = p.real s) (e' : p' = p.idl b []) :
    Ge (2 ^ w) b (Z / (2 ^ w : Nat)) t (.coin a) p' := by rw [funext e, e']; exact fresh p wr le
theorem E.Wr.fill {A : E} : ∀ {n q}, A.Wr (2 ^ w) n q → (A.fill Q).Wr (2 ^ w) q := by
  induction A with
  | ret => exact fun _ => trivial
  | coin k ih => exact fun h v _ => ih v (h v)
  | ask c k ih => exact fun h => ⟨h.1, fun v _ => ih v (h.2 v)⟩
  | field a par A m k ih =>
    exact fun h => ⟨h.1 _, fun _ _ => ⟨h.1 _, fun _ _ => ⟨h.1 _, fun _ _ => ⟨h.1 _, fun _ _ => (ih _ (h.2.2 _)).mono (by omega)⟩⟩⟩⟩
  | pay y sa he hr fp ψ pl k ih =>
    intro n q ⟨_, _, l, h⟩
    simp only [E.fill, R.Wr, gc, List.length_cons, List.length_nil]
    repeat (first | exact (ih _ _ (h _ _)).mono (by omega) | refine ⟨by omega, ?_⟩ | refine ⟨by positivity, ?_⟩ | intro _)
theorem E.Wr.code {A : E} {md} : ∀ {n q}, A.Wr (2 ^ w) n q → (A.code Q md).Wr (2 ^ w) q := by
  induction A with
  | ret => exact fun _ => trivial
  | coin k ih => exact fun h v _ => ih v (h v)
  | ask c k ih => exact fun h => ⟨h.1, fun v _ => ih v (h.2 v)⟩
  | field a par A m k ih =>
    exact fun h => ⟨h.1 _, fun _ _ => ⟨h.1 _, fun _ _ => ⟨h.1 _, fun _ _ => ⟨h.1 _, fun _ _ => (ih _ (h.2.2 _)).mono (by omega)⟩⟩⟩⟩
  | pay y sa he hr fp ψ pl k ih =>
    intro n q ⟨m, _, l, h⟩
    have := m hr (by simp)
    simp only [E.code, R.Wr, gc, List.length_cons, List.length_nil]
    repeat (first | exact (ih _ _ (h _ _)).mono (by omega) | refine ⟨by omega, ?_⟩ | refine ⟨by positivity, ?_⟩ | intro _)
theorem real_ite {s c} [Decidable c] {p q : R} : (if c then p else q).real s = if c then p.real s else q.real s := by split <;> rfl
theorem idl_ite {u c} [Decidable c] {p q : R} : (if c then p else q).idl b u = if c then p.idl b u else q.idl b u := by split <;> rfl
theorem lift_ite {c} [Decidable c] {p q : Pg} : (if c then p else q).lift = if c then p.lift else q.lift := by split <;> rfl
theorem wr_ite {N c q a} [Decidable c] {p : R} (h : p.Wr N q) : (if c then .ret a else p).Wr N q := by split; exacts [trivial, h]
set_option maxHeartbeats 1000000 in
theorem filler {Z : Nat} (A : E) : ∀ n q t u, A.Wr (2 ^ w) n q → t + q ≤ Z →
    Ge (2 ^ w) b (4 * n * (Z / (2 ^ w : Nat))) t ((A.code Q true).idl b u) ((A.fill Q).idl b u) := by
  induction A with
  | ret => exact fun _ _ _ _ _ _ _ _ _ _ => le_add_of_nonneg_right (by positivity)
  | coin k ih => exact fun n q t u h l => .coin fun v _ => ih v n q t u (h v) l
  | ask c k ih => exact fun n q t u h l => .ask fun v _ => ih v n _ _ u (h.2 v) (by have := h.1; omega)
  | field a par A m k ih =>
    intro n q t u h l; simp only [E.code, E.fill, R.idl]
    iterate 4 refine .ite (by positivity) (.coin fun _ _ => ?_)
    exact ih _ n _ t _ (h.2.2 _) (by omega)
  | pay y sa he hr fp ψ pl k ih =>
    intro n q t u ⟨m, n1, l, h⟩ le
    simp only [List.forall_mem_cons] at m
    obtain ⟨m1, m2, m3, m4, m5, m6, -⟩ := m
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hN : 0 < 2 ^ w := by positivity
    generalize hF : (fun r l u => ((k r l).fill Q).idl b u) = F
    have hF' : ∀ r l u, ((k r l).fill Q).idl b u = F r l u := fun _ _ _ => hF ▸ rfl
    have wF : ∀ r l u q', q - 80 ≤ q' → (F r l u).lift.Wr (2 ^ w) q' := fun r l u _ x => hF' r l u ▸ ((h r l).fill.mono x).idl
    have ih := fun r l t u x => hF' r l u ▸ ih r l n _ t u (h r l) x
    rw [show (4 * (n + 1 : Nat) * (Z / (2 ^ w : Nat)) : ℚ) = 4 * n * (Z / (2 ^ w : Nat)) + Z / (2 ^ w : Nat) + Z / (2 ^ w : Nat) +
      Z / (2 ^ w : Nat) + Z / (2 ^ w : Nat) by push_cast; ring]
    simp only [E.code, E.fill, R.idl, if_true, hF']
    refine .ask fun tx _ => Ge.trans (Ge.trans ?_ (fresh' (q := q - 2) (.hon (9, [fp, y.v, tx, hr]) 0 fun sd =>
      .ask (gc 11 [sd, ψ]) fun rcm => .ask (.own, [rcm, y.pk]) fun κ => .ask (.cm, [κ, ψ, y.v]) fun cm =>
      if (64 * sa + 12, [fp, cm, pl]) ∈ u then .ret (!b) else .coin fun e => .coin fun f =>
      .ask (gc 13 [(Q.enc (Q.gen f).1 e).1]) fun hc => if (64 * sa + 21, [0, hc]) ∈ (64 * sa + 12, [fp, cm, pl]) :: u then .ret (!b) else
      .coin fun w4 => if (64 * sa + 22, [0, hc, cm]) ∈ (64 * sa + 21, [0, hc]) :: (64 * sa + 12, [fp, cm, pl]) :: u then .ret (!b) else .coin fun w6 =>
      .coin fun w1 => .coin fun w2 => .coin fun w3 => .coin fun w5 => .hon (23, [0, hc]) y.v fun w7 =>
      .hon (23, [1, hc]) y.k fun w8 => .hon (23, [2, hc]) pl fun w9 => .hon (23, [3, hc]) y.text fun w10 =>
      (F rcm [(Q.enc (Q.gen f).1 e).1, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10]
        ((64 * sa + 22, [0, hc, cm]) :: (64 * sa + 21, [0, hc]) :: (64 * sa + 12, [fp, cm, pl]) :: u)).lift) ?_ (by simp [gc]; omega) (fun _ => rfl) rfl)) ?_
    · simp only [R.real, real_ite, lift_real, Nat.zero_xor]
      refine .coin fun ξ _ => .ask fun sd _ => .ask fun rcm _ => .ask fun κ _ => .ask fun cm _ => .ite (by positivity) <|
        .coin fun e _ => .coin fun f _ => ?_
      generalize (Q.enc (Q.gen f).1 e).1 = c
      let Rm : Nat → R := fun hc => if (64 * sa + 21, [0, hc]) ∈ (64 * sa + 12, [fp, cm, pl]) :: u then .ret (!b) else
        .coin fun w4 => if (64 * sa + 22, [0, hc, cm]) ∈ (64 * sa + 21, [0, hc]) :: (64 * sa + 12, [fp, cm, pl]) :: u then .ret (!b) else .coin fun w6 =>
        .hon (20, [0]) y.k fun w1 => .hon (20, [1]) pl fun w2 => .hon (26, [0, cm]) ξ fun w3 => .hon (27, [0, cm]) y.pk fun w5 =>
        .ask (gc 23 [0, ξ, hc]) fun a7 => .ask (gc 23 [1, ξ, hc]) fun a8 => .ask (gc 23 [2, ξ, hc]) fun a9 =>
        .ask (gc 23 [3, ξ, hc]) fun a10 => (F rcm [c, w1, w2, w3, w4, w5, w6, y.v ^^^ a7, y.k ^^^ a8, pl ^^^ a9, y.text ^^^ a10]
          ((64 * sa + 22, [0, hc, cm]) :: (64 * sa + 21, [0, hc]) :: (64 * sa + 12, [fp, cm, pl]) :: u)).lift
      refine Ge.trans (Ge.trans ?_ (fresh' (q := q - 16) (.ask (gc 13 [c]) fun hc => .hon (14, [he, hc]) 0 fun μ => ((Rm hc).real μ).lift) ?_
        (by simp [gc]; omega) (fun _ => rfl) (by simp only [R.idl, lift_idl]; rfl)))
        (.ask fun hc _ => fresh' (q := q - 20) (Rm hc) ?_ (by simp [gc]; omega) (fun _ => rfl) (by simp [Rm, R.idl, idl_ite, pt, pos]))
      · simp only [Rm, R.real, real_ite, lift_real, Nat.zero_xor]
        refine .coin fun _ _ => .ask fun _ _ => .ask fun _ _ => .ite (by positivity) <| .coin fun _ _ => .ite (by positivity) <| .coin fun _ _ => ?_
        iterate 8 refine .ask fun _ _ => ?_
        exact ih _ _ _ _ (by simp [gc]; omega)
      · simp only [Rm, R.real, real_ite, lift_real, Pg.lift, lift_ite]
        repeat (first | with_reducible refine wr_ite ?_ | refine ⟨hN, ?_⟩ |
          refine ⟨by simp [gc, pt, pos]; omega, ?_⟩ | intro _ _ | exact wF _ _ _ _ (by simp [gc, pt, pos]; omega))
      · repeat (first | with_reducible refine wr_ite ?_ | refine ⟨by assumption, ?_⟩ |
          refine ⟨by simp [gc]; omega, ?_⟩ | intro _ _ | exact wF _ _ _ _ (by simp [gc]; omega))
    · repeat (first | with_reducible refine wr_ite ?_ | refine ⟨by assumption, ?_⟩ |
        refine ⟨by simp [gc]; omega, ?_⟩ | intro _ _ | exact wF _ _ _ _ (by simp [gc]; omega))
    · simp only [R.idl, idl_ite, lift_idl, List.mem_cons, Prod.mk.injEq, List.cons.injEq, List.not_mem_nil, Nat.reduceEqDiff,
        false_and, and_false, or_false, false_or, if_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero]
      refine fresh' (q := q - 5) (.hon (11, [ψ]) 0 fun rcm => Pg.lift _) ?_ (by simp [gc]; omega)
        (fun s => by simp only [R.real, lift_real, Nat.zero_xor]; rfl) (by simp only [R.idl, lift_idl]; rfl)
      simp only [Pg.lift, lift_ite]
      repeat (first | with_reducible refine wr_ite ?_ | refine ⟨hN, ?_⟩ |
        refine ⟨by simp [gc]; omega, ?_⟩ | intro _ _ | exact wF _ _ _ _ (by simp [gc]; omega))
def R.W2 (N U : Nat) : R → Nat → Prop
  | .ret _, _ => True | .ask c k, q => c.2.length ≤ q ∧ ∀ v < N, (k v).W2 N U (q - c.2.length)
  | .coin k, q => ∀ v < N, (k v).W2 N U q
  | .hon y m k, q => m < N ∧ y.1 / 32 < U ∧ y.2.length + 2 ≤ q ∧ ∀ v < N, (k v).W2 N U (q - (y.2.length + 2))
theorem R.W2.mono {N U} {p : R} : ∀ {q q'}, p.W2 N U q → q ≤ q' → p.W2 N U q' := by
  induction p with
  | ret => exact fun _ _ => trivial
  | coin k ih => exact fun h l v x => ih v (h v x) l
  | hon y m k ih => exact fun h l => ⟨h.1, h.2.1, h.2.2.1.trans l, fun v x => ih v (h.2.2.2 v x) (by omega)⟩
  | ask c k ih => exact fun h l => ⟨h.1.trans l, fun v x => ih v (h.2 v x) (by omega)⟩
theorem E.Wr.w2 {A : E} {md U} : ∀ {n q l}, A.Wr (2 ^ w) n q → A.Once U l → (A.code Q md).W2 (2 ^ w) (2 * U) q := by
  induction A with
  | ret => exact fun _ _ => trivial
  | coin k ih => exact fun h g v _ => ih v (h v) (g v)
  | ask c k ih => exact fun h g => ⟨h.1, fun v _ => ih v (h.2 v) (g v)⟩
  | field a par A m k ih =>
    intro n q l ⟨m, _, h⟩ ⟨_, _, g⟩
    simp only [E.code, R.W2, List.length_cons, List.length_nil]
    repeat (first | exact (ih _ (h _) (g _)).mono (by omega) | refine ⟨m _, ?_⟩ | refine ⟨by omega, ?_⟩ | intro _)
  | pay y sa he hr fp ψ pl k ih =>
    intro n q l ⟨m, _, l, h⟩ ⟨_, g⟩
    have := m hr (by simp)
    simp only [E.code, R.W2, gc, List.length_cons, List.length_nil]
    repeat (first | exact (ih _ _ (h _ _) (g _ _)).mono (by omega) | refine ⟨by omega, ?_⟩ | refine ⟨by positivity, ?_⟩ | intro _)
/-- keys below j are ideal, key j is the secret, keys above are σ -/
def R.part (b : Bool) (σ : Nat → Nat) (j : Nat) : R → List (Nat × List Nat) → R
  | .ret a, _ => .ret a | .ask c k, u => .ask c fun v => (k v).part b σ j u | .coin k, u => .coin fun v => (k v).part b σ j u
  | .hon y m k, u => if y.1 / 32 < j then if y ∈ u then .ret (!b) else .coin fun v => (k v).part b σ j (y :: u)
      else if y.1 / 32 = j then .hon (y.1 % 32, y.2) m fun v => (k v).part b σ j u
      else .ask (pt (σ (y.1 / 32)) (y.1 % 32, y.2)) fun v => (k (m ^^^ v)).part b σ j u
theorem part_wr {σ j U} (p : R) : ∀ u q, p.W2 (2 ^ w) U q → (p.part b σ j u).Wr (2 ^ w) q := by
  induction p with
  | ret => exact fun _ _ _ => trivial
  | coin k ih => exact fun u q h v x => ih v u q (h v x)
  | ask c k ih => exact fun u q h => ⟨h.1, fun v x => ih v u _ (h.2 v x)⟩
  | hon y m k ih =>
    intro u q ⟨a, _, c, h⟩
    have l : (pt (σ (y.1 / 32)) (y.1 % 32, y.2)).2.length = y.2.length + 2 := by simp [pt, gc]; omega
    rw [R.part]; split_ifs
    exacts [trivial, fun v x => (ih v _ _ (h v x)).mono (by omega), ⟨a, fun v x => (ih v _ _ (h v x)).mono (by omega)⟩,
      ⟨l ▸ c, fun v x => l ▸ ih _ _ _ (h _ (Nat.xor_lt_two_pow a x))⟩]
theorem part_upd {σ j s} (p : R) : ∀ u, p.part b (update σ j s) j u = p.part b σ j u := by
  induction p with
  | hon y m k ih => intro u; simp only [R.part, ih]; split_ifs <;> simp [*]
  | _ => simp [R.part, *]
theorem part_zero {σ} (p : R) : (p.part b σ 0 []).real (σ 0) = p.many σ := by
  induction p with
  | hon y m k ih => simp only [R.part, R.many, Nat.not_lt_zero, if_false]; split <;> simp [R.real, *]
  | _ => simp [R.part, R.real, R.many, *]
theorem part_succ {σ j} (p : R) : ∀ u u2 u', (∀ y, y.1 / 32 < j → (y ∈ u ↔ y ∈ u')) → (∀ y, y.1 / 32 = j → ((y.1 % 32, y.2) ∈ u2 ↔ y ∈ u')) →
    (p.part b σ j u).idl b u2 = (p.part b σ (j + 1) u').real (σ (j + 1)) := by
  induction p with
  | ret => intros; rfl
  | ask c k ih | coin k ih => intro u u2 u' a c; simp only [R.part, R.idl, R.real, ih _ u u2 u' a c]
  | hon y m k ih =>
    intro u u2 u' a c
    simp only [R.part]
    rcases lt_trichotomy (y.1 / 32) j with l | l | l
    · simp only [l, Nat.lt_succ_of_lt l, if_true, a y l, idl_ite, real_ite, R.idl, R.real]
      rw [funext fun v => ih v (y :: u) u2 (y :: u') (fun z x => by simp [a z x]) fun z x => by
        rw [c z x, List.mem_cons, or_iff_right]; rintro rfl; omega]
    · simp only [l, lt_irrefl, Nat.lt_succ_self, if_true, if_false, c y l, real_ite, R.idl, R.real]
      rw [funext fun v => ih v u ((y.1 % 32, y.2) :: u2) (y :: u') (fun z x => by
        rw [a z x, List.mem_cons, or_iff_right]; rintro rfl; omega) fun z x => by
        rw [List.mem_cons, List.mem_cons, c z x, Prod.ext_iff, Prod.ext_iff]
        exact or_congr_left (and_congr_left' (by dsimp only; omega))]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      split <;> simp only [R.idl, R.real, ih _ u u2 u' a c, *]
theorem part_top {σ U s N} (p : R) : ∀ u q T L, p.W2 N U q → Cov N T L → (p.idl b u).pr N b T = ((p.part b σ U u).real s).pr N b T := by
  induction p with
  | ret => intros; rfl
  | coin k ih => exact fun u q T L h c => avg_congr fun v x => ih v u q T L (h v x) c
  | hon y m k ih =>
    intro u q T L h c; rw [R.part, if_pos h.2.1, R.idl]; split; · rfl
    exact avg_congr fun v x => ih v _ _ T L (h.2.2.2 v x) c
  | ask d k ih =>
    intro u q T L h c; simp only [R.part, R.idl, R.real, Pg.pr]
    cases e : T d with
    | some v => exact ih v u _ T L (h.2 v (c d v e).1) c
    | none => exact avg_congr fun v x => ih v u _ _ _ (h.2 v x) (c.upd x)
theorem many {U q} (p : R) (h : p.W2 (2 ^ w) U q) : (p.idl b []).pr (2 ^ w) b (fun _ => none) ≤
    Ex (2 ^ w) (List.range U) (fun σ => (p.many σ).pr (2 ^ w) b fun _ => none) + U * (q / (2 ^ w : Nat)) := by
  have hN : 0 < 2 ^ w := by positivity
  have : ∀ j ≤ U, Ex (2 ^ w) (List.range U) (fun σ => ((p.part b σ j []).real (σ j)).pr (2 ^ w) b fun _ => none) ≤
      Ex (2 ^ w) (List.range U) (fun σ => (p.many σ).pr (2 ^ w) b fun _ => none) + j * (q / (2 ^ w : Nat)) := by
    intro j; induction j with
    | zero => simp [part_zero]
    | succ j ih =>
      intro l; have a := ih (by omega)
      rw [Ex_re hN (List.mem_range.2 l)] at a
      have c := Ex_mono (N := 2 ^ w) (List.range U) fun σ =>
        fresh (b := b) (t := 0) (Z := q) _ (part_wr (b := b) (σ := σ) (j := j) p [] q h) (by omega) (fun _ => none) [] nofun le_rfl
      rw [Ex_add, Ex_const hN] at c
      simp only [part_succ p [] [] [] (by simp) (by simp), part_upd, update_self, Pg.pr] at a c
      rw [Nat.cast_succ]; linarith
  have := this U le_rfl
  simpa only [← part_top p [] q (fun _ => none) [] h nofun, Ex_const hN] using this
end PrunedLedger.MemoHops
