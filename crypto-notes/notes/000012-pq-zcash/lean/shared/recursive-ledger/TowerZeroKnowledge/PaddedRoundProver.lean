import TowerZeroKnowledge.VerifierProgramRuns
/-! The prover of the padded rounds, halvings, layers and stages: true words plus pads. Complete; the pads are read off the words. -/
open Finset Classical
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open VP IndexMaps
attribute [local irreducible] instFintypeQ
namespace AP
variable (d : ℕ → Q)
/-- T n rs = the true value after the coins rs, n rounds to go -/
noncomputable def crA (T : ℕ → List Q → Q) : List Q → List Q → PX → AP (List Q × PX)
  | [], rs, v => ret (rs, v)
  | c :: l, rs, v => rcv 2 (fun i => cof 2 (fun x => T l.length (rs ++ [x])) (i + 1) + d (v.j + i)) fun m => ch 1 fun x => crA T l (rs ++ [x]) ((v.tk (c + x) (m 0)).tk (c + x * x) (m 1))
noncomputable def qrA (T : ℕ → List Q → Q) : ℕ → List Q → PX → AP (List Q × PX)
  | 0, rs, v => ret (rs, v)
  | n + 1, rs, v => rcv 2 (fun i => cof 2 (fun x => T n (rs ++ [x])) (2 * i) + d (v.j + i)) fun m => ch 1 fun x => qrA T n (rs ++ [x]) (v.qd x x m)
def up2 (e : ℕ) (a : ℕ → Q) (i : ℕ) : Q := if (e + 1) / 2 + i < e then a ((e + 1) / 2 + i) else 0
def haA (g : ℕ) : ℕ → ℕ → (ℕ → Q) → (ℕ → Q) → PX → AP (PX × Q × Array Q × Array Q)
  | 0, _, a, _, v => rcv 1 (fun _ => a 0) fun a => ch g fun r => ret (v.ad (r * a 0), 1, #[r], #[a 0])
  | n + 1, e, a, b, v => rcv 2 (fun i => (∑ j ∈ range ((e + 1) / 2), if i = 0 then a j * up2 e b j else up2 e a j * b j) + d (v.j + i)) fun m => ch 1 fun x => tst (x ≠ 0) <|
      (haA g n ((e + 1) / 2) (fun i => a i + x * up2 e a i) (fun i => up2 e b i + x * b i) (v.qd x 0 m)).bind fun o => let h := (e + 1) / 2
      ret (o.1, o.2.1 * x, tb e fun i => if i < h then gd o.2.2.1 i else gd o.2.2.1 (i - h) * x, tb e fun i => if i < h then gd o.2.2.2 i * x else gd o.2.2.2 (i - h))
def idA (g e : ℕ) (a b : ℕ → Q) (v : PX) : AP (PX × Q × Array Q × Array Q) :=
  (haA d g (lg (e + 1)) (e + 1) (fun i => trunc e a i + (if i = e then 1 else 0) * d v.j) (trunc e b) { v with j := v.j + 1 }).bind fun o => ret (o.1.on v.j (gd o.2.2.1 e), o.2)
/-- X l I x = bit x of state I after l rounds -/
noncomputable def layA (pre : List Q → Q) (X : ℕ → ℕ → ℕ → Q) : ℕ → List Q → Array Q → PX → AP (List Q × Array Q × PX)
  | 0, c, U, v => ret (c, U, v)
  | l + 1, c, U, v => let t := fun x I => ((src x).map (X l I)).sum
      (crA d (eqv c (fun f => ∑ x ∈ range 1600, gd U x * (f x + (f (nb 1 x) + 1) * f (nb 2 x))) t) c [] (v.ad ((sm 64 fun z => if (KeccakPerm.RC.getD l 0).testBit z then gd U z else 0) * pre c))).bind fun p =>
      (idA d 0 960 (fun i => mle p.1 (t (cL i))) (fun i => ∑ x ∈ range 1600, if cE x = i then gd U x * mle p.1 (t (cR x)) else 0) p.2).bind fun o => layA pre X l p.1 (back1 U o.2.1 o.2.2.1 o.2.2.2) o.1
/-- X l j t = entry t of client j's table at depth l -/
noncomputable def stA (k : Vk) (pre : List Q → Q) (nt : ℕ) (X : ℕ → ℕ → ℕ → Q) : ℕ → List Q → Array Q → PX → AP (List Q × Array Q × PX)
  | 0, c, w, v => ret (c, w, v)
  | l + 1, c, w, v => let p := k.pullA (k.cov (l + 1) 0).toList (0, w); let cu := k.cov (l + 1) 1; let t := fun F j => TowerProofs.dot nt F (X l j)
      let A := fun e t : ℕ => if cu[e]! = t then (1 : Q) else 0; let B := fun e s => ((k.terms (l + 1) e).map fun q => if q.1 = s then gd p.2 q.2 else 0).sum
      (crA d (eqv c (fun f => f (gd p.2) + ∑ e ∈ range cu.size, f (A e) * f (B e)) t) c [] (v.ad (p.1 * pre c))).bind fun y => (idA d 1 cu.size (fun e => mle y.1 (t (A e))) (fun e => mle y.1 (t (B e))) y.2).bind fun o => if o.2.1 = 0 then rej else let t := o.2.1⁻¹
      stA k pre nt X l y.1 (adda p.2 ((List.range cu.size).flatMap fun e => let b := t * gd o.2.2.2 e; (cu[e]!, t * gd o.2.2.1 e) :: (k.terms (l + 1) e).map fun q => (q.1, b * gd p.2 q.2))) (o.1.sc t)
variable {Θ : Type}
theorem cr_tri (T : Θ → _) : ∀ l rs (v : PX), Tri (crM l rs v) (fun τ d => crA d (T τ) l rs v) 0 v.j (·.2.j)
  | [], _, _ => .ret rfl
  | _ :: l, _, _ => .pad 2 le_rfl (Nat.zero_le _) (fun _ _ _ _ _ _ => by simp only [CharTwo.add_cancel_right]) (by omega) fun _ => .ch fun _ => cr_tri T l _ _
theorem qr_tri (T : Θ → _) : ∀ n rs (v : PX), Tri (qrM n rs v) (fun τ d => qrA d (T τ) n rs v) 0 v.j (·.2.j)
  | 0, _, _ => .ret rfl
  | n + 1, _, _ => .pad 2 le_rfl (Nat.zero_le _) (fun _ _ _ _ _ _ => by simp only [CharTwo.add_cancel_right]) (by omega) fun _ => .ch fun _ => qr_tri T n _ _
theorem ha_er (g) : ∀ n e a b v, er (haA d g n e a b v) = haM g n e v
  | 0, _, _, _, _ => rfl
  | n + 1, _, _, _, _ => by simp only [haA, haM, er, er_bind, ha_er g n]
theorem ha_tri (g t) : ∀ n e (a b : Θ → ℕ → Q) (u : ℕ → Q) (v : PX), t < v.j → e ≤ 2 ^ n → (∃ E < e, u E ≠ 0 ∧ ∀ i < e, i ≠ E → u i = 0) →
    Tri (haM g n e v) (fun τ d => haA d g n e (fun i => a τ i + u i * d t) (b τ) v) (t + 1) v.j (·.1.j)
  | 0, e, a, b, u, v, l, q, ⟨E, x, y, _⟩ => .clr l ((show E = 0 by omega) ▸ y) fun _ => .ch fun _ => .ret rfl
  | n + 1, e, a, b, u, v, l, q, ⟨E, x, y, z⟩ => by
    refine .pad 2 le_rfl l (fun _ d d' c _ _ => by simp only [CharTwo.add_cancel_right, c t rfl]) (by omega) fun m => .ch fun r => .tst (fun _ _ => by rw [er_bind, ha_er]; rfl) fun r0 => .bind (nx := (·.1.j)) ?_ (by omega) fun _ => .ret rfl
    have := ha_tri g t n ((e + 1) / 2) (fun τ i => a τ i + r * up2 e (a τ) i) (fun τ i => up2 e (b τ) i + r * b τ i) (fun i => u i + r * up2 e u i) (v.qd r 0 m) (l.trans (Nat.lt_add_of_pos_right (k := 2) two_pos)) (by omega) (by
      unfold up2; by_cases c : E < (e + 1) / 2
      · have k : ∀ i, (if (e + 1) / 2 + i < e then u ((e + 1) / 2 + i) else 0) = 0 := fun i => by split; exacts [z _ ‹_› (by omega), rfl]
        exact ⟨E, c, by simpa only [k, mul_zero, add_zero], fun i p w => by simp only [k, z i (by omega) w, mul_zero, add_zero]⟩
      refine ⟨E - (e + 1) / 2, by omega, by rw [z _ (by omega) (by omega), show (e + 1) / 2 + (E - (e + 1) / 2) = E by omega, if_pos x, zero_add]; exact mul_ne_zero r0 y, fun i p w => ?_⟩
      rw [z i (by omega) (by omega)]; split; rw [z _ ‹_› (by omega)]; all_goals simp)
    convert this using 4; swap; rfl
    funext i; unfold up2; split <;> ring
theorem id_tri (g e) (a b : Θ → ℕ → Q) (v : PX) : Tri (idle g e v) (fun τ d => idA d g e (a τ) (b τ) v) 0 v.j (·.1.j) :=
  .close (.bind (ha_tri g v.j _ _ (fun τ => trunc e (a τ)) (fun τ => trunc e (b τ)) (if · = e then 1 else 0) { v with j := v.j + 1 } v.j.lt_succ_self (VP.le_lg e) ⟨e, e.lt_succ_self, by simp, fun _ _ u => if_neg u⟩) le_rfl fun _ => .ret rfl)
theorem lay_tri (pre) (X : Θ → _) : ∀ l c U (v : PX), Tri (layM pre l c U v) (fun τ d => layA d pre (X τ) l c U v) 0 v.j (·.2.2.j)
  | 0, _, _, _ => .ret rfl
  | l + 1, _, _, _ => (cr_tri ..).bind (Nat.zero_le _) fun _ => (id_tri ..).bind (Nat.zero_le _) fun _ => lay_tri pre X l ..
attribute [local irreducible] crA idA crM idle adda in
theorem st_tri (k : Vk) (pre nt) (X : Θ → _) : ∀ l c w (v : PX), Tri (k.stM pre l c w v) (fun τ d => stA d k pre nt (X τ) l c w v) 0 v.j (·.2.2.j) := fun l => by
  induction l with
  | zero => exact fun _ _ _ => .ret rfl
  | succ l i =>
    intro c w v; simp only [Vk.stM, stA]; generalize k.pullA _ _ = p
    refine (cr_tri ..).bind (Nat.zero_le _) fun _ => (id_tri ..).bind (Nat.zero_le _) fun o => ?_
    by_cases e : o.2.1 = 0; simp only [if_pos e]; exact .rej
    simp only [if_neg e]; generalize o.2.1⁻¹ = t; generalize adda _ _ = w; exact i _ w (o.1.sc t)
theorem cr_cmp {ι} {c : List Q} {F : (ι → Q) → Q} {t} (hF : ∀ f : ι → Q → Q, (∀ m, Deg 1 (f m)) → Deg 2 fun x => F fun m => f m x) : ∀ l rs (v : PX), c.drop rs.length = l → rs.length ≤ c.length → v.ev d = eqv c F t l.length rs →
    Cmp (fun o => o.1.length = c.length ∧ o.2.ev d = F fun m => mle o.1 (t m)) (crA d (eqv c F t) l rs v)
  | [], rs, v, e, u, n => have l := u.antisymm (List.drop_eq_nil_iff.mp e); ⟨l, eqv_end F t l ▸ n⟩
  | a :: l, rs, v, e, _, n => fun m h r => by
    have u : rs.length < c.length := by by_contra x; rw [List.drop_eq_nil_of_le (not_lt.mp x)] at e; cases e
    rw [TowerProofs.Lv.drop_cons u] at e; obtain ⟨rfl, e⟩ := List.cons.inj e
    refine cr_cmp hF _ _ _ (by simpa using e) (by simpa) ?_
    have := cof_eq (D := 2) (f := fun y => eqv c F t l.length (rs ++ [y])) (by simp only [eqv, folds_snoc, List.length_append, List.length_singleton]; exact Deg.sum _ fun j _ => Deg.cmul _ (hF _ fun m => fold_deg _ j))
    have e0 := this 0; have e1 := this 1; have er := this r
    rw [PX.ev_tk, PX.ev_tk, h 0 two_pos, h 1 one_lt_two, n, List.length_cons, eqv_succ F t u]
    simp only [sum_range_succ, sum_range_zero, PX.tk, CharTwo.add_cancel_right, add_zero] at e0 e1 er ⊢
    generalize cof (K := Q) 2 _ = z at *
    linear_combination (1 - c.getD rs.length 0) * e0 + c.getD rs.length 0 * e1 - er + c.getD rs.length 0 * (z 1 + z 2) * two0 (K := Q)
theorem qr_cmp {ι : Type} (T : Finset ι) (A B : ι → ℕ → Q) : ∀ n rs (v : PX), v.ev d = ∑ k ∈ T, TowerProofs.ip n (folds rs (A k)) (folds rs (B k)) →
    Cmp (fun o => o.1.length = rs.length + n ∧ o.2.ev d = ∑ k ∈ T, mle o.1 (A k) * mle o.1 (B k)) (qrA d (fun n rs => ∑ k ∈ T, TowerProofs.ip n (folds rs (A k)) (folds rs (B k))) n rs v)
  | 0, _, _, h => ⟨rfl, by simpa [TowerProofs.ip, mle] using h⟩
  | n + 1, rs, v, h => fun m e x => (qr_cmp T A B n _ _ (by
      have := q_step (g := fun x => ∑ k ∈ T, TowerProofs.ip n (folds (rs ++ [x]) (A k)) (folds (rs ++ [x]) (B k))) (by simp only [folds_snoc]; exact Deg.sum _ fun _ _ => ip_deg _ _ _) x
      rw [PX.ev_qd, e 0 two_pos, e 1 one_lt_two, h, ← this]; simp only [CharTwo.add_cancel_right, add_zero, ip_succ n, sum_add_distrib, folds_snoc]; ring)).mono fun o z => ⟨by have := z.1; simp at this; omega, z.2⟩
theorem ha_cmp {g} : ∀ n e (v : PX) (a b : ℕ → Q) L, 0 < e → e ≤ 2 ^ n → v.ev d = ∑ i ∈ range e, a i * b i + L →
    Cmp (fun o => o.1.ev d = ∑ i ∈ range e, gd o.2.2.1 i * a i + ∑ i ∈ range e, gd o.2.2.2 i * b i + o.2.1 * L) (haA d g n e a b v)
  | 0, e, v, a, b, L, p, q, h => fun m t r => by
    obtain rfl : e = 1 := by omega
    simp [Cmp, gd, PX.ev_ad, h, t 0 one_pos]; ring
  | n + 1, e, v, a, b, L, p, q, h => fun m t x _ => by
    have sp : ∀ G : ℕ → Q, ∑ i ∈ range e, G i = ∑ i ∈ range ((e + 1) / 2), (G i + if (e + 1) / 2 + i < e then G ((e + 1) / 2 + i) else 0) := fun G => by
      rw [sum_add_distrib, ← sum_filter, show (range ((e + 1) / 2)).filter (fun i => (e + 1) / 2 + i < e) = range (e / 2) by ext; simp; omega, ← sum_range_add]; congr 2; omega
    refine (ha_cmp n _ _ _ _ (x * L) (by omega) (by omega) ?_).bind fun o z => z.trans ?_
    · rw [PX.ev_qd, t 0 two_pos, t 1 one_lt_two, h, sp]; simp only [CharTwo.add_cancel_right, add_zero, if_true, one_ne_zero, if_false, mul_add x, mul_sum, add_right_comm _ (x * L), ← sum_add_distrib, up2]
      exact congrArg (· + _) (sum_congr rfl fun i _ => by split <;> ring)
    · simp only [gd_mk, mul_assoc o.2.1, up2]; rw [sp, sp]
      congr 2 <;> exact sum_congr rfl fun i m => by have := mem_range.mp m; rw [if_pos (show i < e by omega), if_pos this]; split <;> simp <;> ring
theorem id_cmp {g} (e) (v : PX) (a b : ℕ → Q) (L) (h : v.ev d = ∑ i ∈ range e, a i * b i + L) :
    Cmp (fun o => o.1.ev d = ∑ i ∈ range e, gd o.2.2.1 i * a i + ∑ i ∈ range e, gd o.2.2.2 i * b i + o.2.1 * L) (idA d g e a b v) := by
  have c : ∀ (G : ℕ → Q → Q → Q), ∑ i ∈ range (e + 1), G i (trunc e a i + (if i = e then 1 else 0) * d v.j) (trunc e b i) = ∑ i ∈ range e, G i (a i) (b i) + G e (d v.j) 0 := fun G => by
    rw [sum_range_succ]; exact congrArg₂ _ (sum_congr rfl fun i m => by have := mem_range.mp m; simp [trunc, this, this.ne]) (by simp [trunc])
  refine (ha_cmp d _ _ _ _ _ L e.succ_pos (VP.le_lg e) ?_).bind fun o z => ?_
  · rw [c fun _ x y => x * y, mul_zero, add_zero]; exact h
  · rw [c fun i x _ => gd o.2.2.1 i * x, c fun i _ y => gd o.2.2.2 i * y] at z; exact (PX.ev_on ..).trans (by linear_combination z + gd o.2.2.1 e * d v.j * two0 (K := Q))
attribute [local irreducible] crA idA Cmp bind in
theorem lay_cmp {pre n} {X : ℕ → ℕ → ℕ → Q} {lv : ℕ → Q} (hp : ∀ c, c.length = n → pre c = mle c lv) : ∀ l, (∀ k < l, ∀ I, ∀ x < 1600, let B := fun x => ((src x).map (X k I)).sum
      X (k + 1) I x = B x + (B (nb 1 x) + 1) * B (nb 2 x) + if x < 64 ∧ (KeccakPerm.RC.getD k 0).testBit x then lv I else 0) → ∀ c U (v : PX), c.length = n → v.ev d = mle c (fun I => ∑ x ∈ range 1600, gd U x * X l I x) →
    Cmp (fun o => o.1.length = n ∧ o.2.2.ev d = mle o.1 fun I => ∑ x ∈ range 1600, gd o.2.1 x * X 0 I x) (layA d pre X l c U v)
  | 0, _, _, _, _, e, h => by unfold layA Cmp; exact ⟨e, h⟩
  | l + 1, hX, c, U, v, e, h => by
    unfold layA; dsimp only
    have cv : ∀ x < 1600, (cE x < 960 ∧ cR x < 1600 ∧ nb 2 x < 1600 ∧ (x < 960 → cL x < 1600) ∧ (cL (cE x) = nb 1 x ∧ cR x = nb 2 x ∨ cL (cE x) = nb 2 x ∧ cR x = nb 1 x)) ∧ ∀ y ∈ src x, y < 1600 := by decide +kernel
    refine (cr_cmp d (c := c) (F := fun f => ∑ x ∈ range 1600, gd U x * (f x + (f (nb 1 x) + 1) * f (nb 2 x))) (t := fun x I => ((src x).map (X l I)).sum) (fun f a => Deg.sum _ fun x _ => Deg.cmul _ (((a _).le one_le_two).add (((a _).add (Deg.const _)).mul (a _)))) c [] _ rfl (Nat.zero_le _) ?_).bind fun p y => ?_
    · rw [PX.ev_ad, h, mle_congr (g := fun I => 1 * (∑ x ∈ range 1600, gd U x * (((src x).map (X l I)).sum + (((src (nb 1 x)).map (X l I)).sum + 1) * ((src (nb 2 x)).map (X l I)).sum)) +
        (sm 64 fun z => if (KeccakPerm.RC.getD l 0).testBit z then gd U z else 0) * lv I) fun I _ => by
          rw [sum_congr rfl fun x m => by rw [hX l l.lt_succ_self I x (mem_range.mp m), mul_add], sum_add_distrib, one_mul, VP.sm_eq, sum_mul]
          exact congrArg _ ((sum_subset (range_mono (show 64 ≤ 1600 by omega)) fun x _ m => by rw [if_neg fun c => m (mem_range.mpr c.1), mul_zero]).symm.trans (sum_congr rfl fun x m => by simp only [mem_range.mp m, true_and, mul_ite, ite_mul, mul_zero, zero_mul])), mle_lin, ← hp c e, mle_eq,
        CharTwo.add_cancel_right, one_mul]
      simp only [eqv, List.length_nil, List.drop_zero, folds_nil, TowerProofs.ip]
    have y2 := y.2
    have bt : ∀ x, mle p.1 (fun I => ((src x).map (X l I)).sum) = ((src x).map fun y => mle p.1 (X l · y)).sum := fun x => Vk.mle_ls p.1 (fun y I => X l I y) _
    generalize hb : (fun x => mle p.1 fun I => ((src x).map (X l I)).sum) = b at y2
    have fb : ∀ G : ℕ → Q, ∑ i ∈ range 960, G i * ∑ x ∈ range 1600, (if cE x = i then gd U x * b (cR x) else 0) = ∑ x ∈ range 1600, G (cE x) * (gd U x * b (cR x)) := fun G => by
      simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun x m => by simp [(cv x (mem_range.mp m)).1.1]
    simp only [show ∀ x, (mle p.1 fun I => ((src x).map (X l I)).sum) = b x from congrFun hb]
    refine (id_cmp d 960 _ (fun i => b (cL i)) (fun i => ∑ x ∈ range 1600, if cE x = i then gd U x * b (cR x) else 0) (∑ x ∈ range 1600, gd U x * (b x + b (nb 2 x))) (y2.trans (Eq.symm ?_))).bind fun o z => lay_cmp hp l (fun k m => hX k (by omega)) _ _ _ (y.1.trans e) (z.trans (Eq.symm ?_))
    · rw [fb, ← sum_add_distrib]; exact sum_congr rfl fun x m => by rcases (cv x (mem_range.mp m)).1.2.2.2.2 with u | u <;> rw [u.1, u.2] <;> ring
    · rw [mle_sum, back1, acc_dot _ _ (by simp only [List.forall_mem_flatMap, List.forall_mem_map, List.mem_range]; exact fun x m => (cv x m).2), List.map_flatMap, ReferenceVerifier.WeightExact.sum_fm]
      simp only [List.map_map, Function.comp_def, List.sum_map_mul_left, ← bt, show ∀ x, (mle p.1 fun I => ((src x).map (X l I)).sum) = b x from congrFun hb]
      refine (Cx.sum_R 1600 _).trans ?_
      rw [acc_dot _ _ (by
        simp only [List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map, List.mem_range, R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨fun x m => (cv x (by omega)).1.2.2.2.1 m, fun x m => ⟨(cv x m).1.2.1, m, (cv x m).1.2.2.1⟩⟩), List.map_append, List.sum_append, List.map_flatMap, ReferenceVerifier.WeightExact.sum_fm, fb, mul_sum, add_assoc, ← sum_add_distrib, List.map_map]
      exact congrArg₂ _ rfl ((Cx.sum_R 1600 _).trans (sum_congr rfl fun x _ => by simp; ring))
open Vk in
theorem st_cmp {k : Vk} (h : k.Sched) {n nf} {ln pub : ℕ → ℕ → TowerField.K} {pre} {lv : ℕ → Q} (hl : ∀ j, lv j = 0 ∨ lv j = 1) (hp : ∀ c, c.length = n → pre c = mle c lv) : ∀ l ≤ k.DM, ∀ c w (v : PX), c.length = n → w.size = k.P.w.size + nf → v.ev d = mle c (fun j => TowerProofs.dot (k.P.w.size + nf) (gd w) fun t => lv j * k.tabl (ln j) (pub j) l t) →
    Cmp (fun o => o.1.length = n ∧ o.2.1.size = k.P.w.size + nf ∧ o.2.2.ev d = mle o.1 fun j => TowerProofs.dot (k.P.w.size + nf) (gd o.2.1) fun t => lv j * k.tabl (ln j) (pub j) 0 t) (stA d k pre (k.P.w.size + nf) (fun l j t => lv j * k.tabl (ln j) (pub j) l t) l c w v)
  | 0, _, _, _, _, a, b, z => ⟨a, b, z⟩
  | l + 1, m, c, w, v, a, b, z => by
    obtain ⟨p1, p2⟩ := pullA_ok h (k.cov (l + 1) 0).toList (0, w) (by simp [b])
    have t := h.trm l m
    have o := fun j => stg_ok h (ln j) (pub j) (nf := nf) m (gd w)
    simp only [Stage.Ok, stg, ← p2] at o; unfold stA; dsimp only
    generalize k.pullA _ _ = p at *; generalize hn : k.P.w.size + nf = nt at *
    let A := fun e t : ℕ => if (k.cov (l + 1) 1)[e]! = t then (1 : Q) else 0
    let B := fun e s => ((k.terms (l + 1) e).map fun q => if q.1 = s then gd p.2 q.2 else 0).sum
    refine (cr_cmp d (c := c) (fun f a => ((a _).le one_le_two).add (Deg.sum _ fun e _ => (a _).mul (a _))) c [] _ rfl (Nat.zero_le _) ?_).bind fun y u => ?_
    · rw [PX.ev_ad, z, mle_congr (g := fun j => p.1 * lv j + 1 * (TowerProofs.dot nt (gd p.2) (fun t => lv j * k.tabl (ln j) (pub j) l t) + ∑ e ∈ range (k.cov (l + 1) 1).size, TowerProofs.dot nt (A e) (fun t => lv j * k.tabl (ln j) (pub j) l t) * TowerProofs.dot nt (B e) fun t => lv j * k.tabl (ln j) (pub j) l t)) fun j _ => by
        rcases hl j with e | e; simp [e, TowerProofs.dot]
        simp only [e, one_mul, mul_one]
        rw [o j, ← ent_sum 40 _ _ t.1.1 t.1.2]; exact congrArg _ (congrArg _ (sum_congr rfl fun y _ => by cases ent _ y <;> simp [TowerProofs.dot, A, B])), mle_lin, ← hp c a, mle_eq, add_right_comm, CharTwo.add_self_eq_zero, zero_add, one_mul]; rfl
    have dm : ∀ F, mle y.1 (fun j => TowerProofs.dot nt F fun t => lv j * k.tabl (ln j) (pub j) l t) = TowerProofs.dot nt F fun t => mle y.1 fun j => lv j * k.tabl (ln j) (pub j) l t := fun F => mle_sum ..
    have u2 := u.2; simp only [dm] at u2 ⊢
    generalize (fun t => mle y.1 fun j => lv j * k.tabl (ln j) (pub j) l t) = ρ at u2 dm ⊢
    have lt : ∀ {i}, i ∈ k.ord → i < nt := fun m => (lt_size h m).trans_le (by omega)
    refine (id_cmp d _ _ _ _ _ (u2.trans (add_comm ..))).bind fun o x => ?_
    split; trivial
    next s0 =>
    subst hn; refine st_cmp h hl hp l (by omega) _ _ _ (u.1.trans a) ((adda_sz ..).trans (p1.trans b)) ?_
    rw [dm, TowerProofs.dot, adda_dot _ _ (List.forall_mem_flatMap.2 fun e m => have q := t.2 e (List.mem_range.1 m); List.forall_mem_cons.2 ⟨lt q.1.1, List.forall_mem_map.2 fun y m => lt (q.2 y m).1.1⟩) _ (p1.trans b), PX.ev_sc, List.map_flatMap, ReferenceVerifier.WeightExact.sum_fm,
      inv_mul_eq_iff_eq_mul₀ s0, mul_add, add_comm, x, ← sum_add_distrib]
    refine congrArg (· + _) (Eq.symm ((congrArg _ (Cx.sum_R _ _)).trans ((mul_sum ..).trans (sum_congr rfl fun i m => ?_))))
    have q := t.2 i (mem_range.1 m)
    rw [ls_dot _ _ _ _ _ fun y m => lt (q.2 y m).1.1]
    simp only [TowerProofs.dot, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, lt q.1.1, if_true, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, mul_assoc, List.sum_map_mul_left]
    field_simp
end AP
end TowerProofs.ReferenceVerifier
