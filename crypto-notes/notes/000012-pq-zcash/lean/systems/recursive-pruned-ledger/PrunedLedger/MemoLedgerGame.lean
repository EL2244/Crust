import PrunedLedger.CoinAveraging
import PrunedLedger.ClosedPayeeGame
import PrunedLedger.HidingBound
namespace PrunedLedger.MemoHops
open Hide Function
variable {P : Rows} {S : Setup} {Q : M.Kem} {N par U G n : Nat} {ke : Fin G → Nat} {o : Fin G → Nat → Nat} {l : List Nat}
theorem digs_eq {B} : ∀ l : List Nat, l.sum < B → digs B l.length (l.foldr (fun x m => x + B * m) 0) = l
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.sum_cons] at h
    rw [List.length_cons, List.foldr_cons, digs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega),
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add, digs_eq l (by omega)]
theorem encodek (l) : decode (encode l) = l := by simp only [decode, encode, Nat.unpair_pair]; exact digs_eq l (by omega)
def avgs (N : Nat) : Nat → (List Nat → ℚ) → ℚ | 0, f => f [] | n + 1, f => avg N fun v => avgs N n fun τ => f (v :: τ)
theorem avgs_avg : ∀ n (f : List Nat → Nat → ℚ), avgs N n (fun τ => avg N (f τ)) = avg N fun v => avgs N n (f · v)
  | 0, _ => rfl
  | n + 1, f => by simp only [avgs, avgs_avg n]; exact avg_comm _
theorem avgs_near (hN : 0 < N) {c} : ∀ n {f g : List Nat → ℚ}, (∀ τ, |f τ - g τ| ≤ c) → |avgs N n f - avgs N n g| ≤ c
  | 0, _, _, h => h _
  | n + 1, _, _, h => avg_near hN fun _ => avgs_near hN n fun _ => h _
theorem avgs_const (hN : 0 < N) (c) : ∀ n, avgs N n (fun _ => c) = c
  | 0 => rfl
  | n + 1 => by simp only [avgs, avgs_const hN c n, avg_const hN]
theorem dropO (hN : 0 < N) (c) (p : O Tag) : ∀ T : Table Tag, T c = none → pr N true p T = avg N fun v => pr N true p (update T c (some v)) := by
  induction p with
  | ret => intro T _; exact (avg_const hN _).symm
  | coin k ih => intro T h; simp only [pr]; rw [avg_comm]; exact avg_congr fun v _ => ih v T h
  | note _ _ _ ih | flag _ _ _ ih => exact ih
  | ask d k ih =>
    intro T h
    by_cases e : d = c
    · subst e; simp only [pr, h, update_self]
    simp only [pr, update_of_ne e]
    cases T d with
    | some v => exact ih v T h
    | none =>
      simp only []; rw [avg_comm]
      exact avg_congr fun v _ => by rw [ih v _ ((update_of_ne (Ne.symm e) ..).trans h)]; simp only [update_comm e]
theorem ask_idle (hN : 0 < N) {p c} {k : Nat → O Tag} (h : ∀ v T, pr N true (k v) T = pr N true p T) (T) :
    pr N true (.ask c k) T = pr N true p T := by
  rw [pr]; cases e : T c; exacts [by simp only [h, ← dropO hN c p T e], h _ _]
mutual
theorem ev_idle (hN : 0 < N) {p} : ∀ (x : T) {k : Nat → O Tag}, (∀ v T, pr N true (k v) T = pr N true p T) →
    ∀ T, pr N true (evR x k) T = pr N true p T
  | .w _, _, h => h _ | .atom _, _, h => ask_idle hN h | .h _ a, _, h => evs_idle hN a fun _ => ask_idle hN h
theorem evs_idle (hN : 0 < N) {p} : ∀ (a : List T) {k : List Nat → O Tag}, (∀ v T, pr N true (k v) T = pr N true p T) →
    ∀ T, pr N true (evRs a k) T = pr N true p T
  | [], _, h => h _ | x :: a, _, h => ev_idle hN x fun _ => evs_idle hN a fun _ => h _
end
def mer (π : Table Tag) (T : Call → Option Nat) : Table Tag := fun c => (π c).or ((pub c).bind T)
theorem pub_inj {c c' d} (h : pub c = some d) (g : pub c' = some d) : c' = c := by
  cases c <;> cases c' <;> simp [pub] at h g; obtain ⟨_, rfl⟩ := h; cases g.2; rfl
theorem mer_priv {π T c v} : mer (update π c (some v)) T = update (mer π T) c (some v) :=
  (update_eq_iff.2 ⟨by simp [mer], fun _ e => by simp only [mer, update_of_ne e]⟩).symm
theorem mer_pub {π T c d v} (h : pub c = some d) : mer (update π c (some v)) (update T d (some v)) = update (mer π T) c (some v) :=
  (update_eq_iff.2 ⟨by simp [mer], fun x e => by
    simp only [mer, update_of_ne e]; congr 1
    cases g : pub x with
    | none => rfl
    | some y => exact (update_of_ne (fun q : y = d => e (pub_inj h (q ▸ g))) ..).symm⟩).symm
def Eq' (Q : M.Kem) (N n : Nat) (ke : Fin G → Nat) (o : Fin G → Nat → Nat) (l : List Nat) (a : Table Tag → E2 G) (p : List Nat → O Tag) : Prop :=
  ∀ π T, (((a π).inst ke o l).pure Q).pr N true T = avgs N n fun τ => pr N true (p τ) (mer π T)
local notation "EQ" => Eq' Q N n ke o l
theorem look_eq {c k} {k' : List Nat → Nat → O Tag} (h : ∀ v, EQ (k v) (k' · v)) : EQ (lookE c · k) fun τ => .ask c (k' τ) := by
  intro π T; simp only [lookE, pr]
  cases u : π c with
  | some v => simp only [show mer π T c = some v by simp [mer, u]]; exact h _ _ _
  | none =>
  cases e : pub c with
  | some d =>
    have m : mer π T c = T d := by simp [mer, e, u]
    simp only [E2.inst, E.pure, Pg.pr, m]
    cases q : T d with
    | none => simp only [avgs_avg, h _ _ _, mer_pub e]
    | some v => simp only [h _ _ _, mer_priv]; rw [← q, ← m, update_eq_self]
  | none => simp only [show mer π T c = none by simp [mer, e, u], E2.inst, E.pure, Pg.pr, avgs_avg, h _ _ _, mer_priv]
mutual
theorem ev_eq : ∀ (x : T) {k} {k' : List Nat → Nat → O Tag}, (∀ v, EQ (k v) (k' · v)) → EQ (evE x · k) fun τ => evR x (k' τ)
  | .w _, _, _, h => h _ | .atom _, _, _, h => look_eq h
  | .h t a, _, k', h => evs_eq a (k' := fun τ vs => .ask (.call t vs) (k' τ)) fun _ => look_eq h
theorem evs_eq : ∀ (a : List T) {k} {k' : List Nat → List Nat → O Tag}, (∀ v, EQ (k v) (k' · v)) → EQ (evEs a · k) fun τ => evRs a (k' τ)
  | [], _, _, h => h _
  | x :: a, _, k', h => ev_eq x (k' := fun τ v => evRs a fun vs => k' τ (v :: vs)) fun v =>
      evs_eq a (k' := fun τ vs => k' τ (v :: vs)) fun _ => h _
end
def Par (Q : M.Kem) (N n : Nat) (ke : Fin G → Nat) (o : Fin G → Nat → Nat) (l : List Nat) {α} (m : M α) : Prop :=
  ∀ k (k' : List Nat → α → Play Tag), (∀ a, Eq' Q N n ke o l (hd Q N (k a)) fun τ => Hide.real (k' τ a)) →
    Eq' Q N n ke o l (hd Q N (m k)) fun τ => Hide.real (m (k' τ))
local notation "PA" => Par Q N n ke o l
theorem Par.pure {α} {a : α} : PA (pure a) := fun _ _ h => h a
theorem Par.bind {α β} {m : M α} {f : α → M β} (h : PA m) (g : ∀ a, PA (f a)) : PA (m >>= f) :=
  fun k k' q => h _ (fun τ a => f a (k' τ)) fun a => g a k k' q
theorem Par.each {α β} {f : α → M β} (h : ∀ a, PA (f a)) : ∀ x : List α, PA (each f x)
  | [] => .pure | a :: x => (h a).bind fun _ => (Par.each h x).bind fun _ => .pure
theorem Par.shw {x} : PA (shw x) := fun _ k' h => ev_eq x (k' := fun τ v => Hide.real (k' τ v)) h
theorem Par.dec {t a} : PA (dec (.h t a)) := fun _ k' h => ev_eq (.h t a) (k' := fun τ v => Hide.real (k' τ v)) h
theorem Par.ask {t a} : PA (Play.ask t a : M Nat) := fun _ k' h => look_eq (k' := fun τ v => Hide.real (k' τ v)) h
theorem Par.eqT {x y} : PA (eqT x y) := fun _ k' h => ev_eq x (k' := fun τ u => evR y fun v => Hide.real (k' τ (u = v)))
  fun u => ev_eq y (k' := fun τ v => Hide.real (k' τ (u = v))) fun _ => h _
theorem Par.memT {x y} : PA (memT x y) := (Par.each (fun _ => .eqT) _).bind fun _ => .pure
theorem Par.nodupT : ∀ x, PA (nodupT x) | [] => .pure | _ :: x => Par.memT.bind fun _ => (Par.nodupT x).bind fun _ => .pure
theorem Par.accept {K ch k M} : PA (acceptT P K ch k M) :=
  Par.eqT.bind fun _ => Par.memT.bind fun _ => (Par.each (fun _ => .eqT) _).bind fun _ => .pure
theorem Par.cm : ∀ x, PA (askCmP x)
  | [] => fun _ _ h => h _
  | M :: x => fun k k' h => Par.ask _ (fun τ κ => .ask .cm [κ, M.ψ, M.v] fun v => askCmP x fun cm => k' τ fun y => if y = M then v else cm y)
      fun _ => Par.ask _ (fun τ v => askCmP x fun cm => k' τ fun y => if y = M then v else cm y) fun v =>
        Par.cm x _ (fun τ cm => k' τ fun y => if y = M then v else cm y) fun _ => h _
theorem Par.move {rs} {h : Hon U T} {B} (m : Pair U) (s) : PA (moveT P S rs h B (m.move s)) := by
  have sh : ∀ x, PA (PrunedLedger.each PrunedLedger.shw x) := Par.each fun _ => .shw
  cases m with
  | credit => exact Par.accept.bind fun _ => .pure
  | plan =>
    refine Par.bind ((Par.nodupT _).bind fun _ => (Par.each (fun _ => .eqT) _).bind fun _ => .pure) fun _ => ?_
    split
    exacts [Par.dec.bind fun _ => (Par.each (fun _ => .dec) _).bind fun _ => (sh _).bind fun _ =>
      (Par.each (fun _ => .ask) _).bind fun _ => .pure, .pure]
  | release =>
    simp only [Pair.move, moveT]; split; · exact .pure
    refine Par.bind ((Par.each (fun _ => .accept) _).bind fun _ => Par.bind (Par.each (fun _ => Par.each (fun _ =>
      Par.bind (Par.each (fun _ => .memT) _) fun _ => Par.bind (Par.each (fun _ => .memT) _) fun _ => .pure) _) _) fun _ => .pure) fun _ => ?_
    split
    exacts [(sh _).bind fun _ => (Par.each (fun _ => Par.shw.bind fun _ => Par.shw.bind fun _ => .pure) _).bind fun _ =>
      Par.shw.bind fun _ => Par.shw.bind fun _ => Par.shw.bind fun _ => .pure, .pure]
  | _ => exact (sh _).bind fun _ => Par.pure.bind fun _ => .pure
theorem game_cm {rs} {h : Hon U T} {B} : ∀ x k, gameT P S rs (askCm x k) h B = askCmP x fun cm => gameT P S rs (k cm) h B
  | [], _ => rfl
  | _ :: x, k => by simp only [askCm, askCmP, gameT, game_cm x]
theorem show_idle (hN : 0 < N) {p y k} (h : ∀ v, EQ (hd Q N (k v)) p) : EQ (hd Q N (shw y k)) p := fun π T =>
  (ev_eq y (k' := fun τ _ => p τ) h π T).trans (congrArg _ (funext fun τ => ev_idle hN y (fun _ _ => rfl) _))
theorem shows_idle (hN : 0 < N) {p} : ∀ (x : List T) {k}, (∀ vs : List Nat, vs.length = x.length → EQ (hd Q N (k vs)) p) →
    EQ (hd Q N (each shw x k)) p
  | [], _, h => h [] rfl
  | y :: x, k, h => fun π T => (ev_eq y (k' := fun τ _ => p τ) (fun v => shows_idle hN x (k := fun vs => k (v :: vs))
      fun _ e => h _ (congrArg (· + 1) e)) π T).trans (congrArg _ (funext fun τ => ev_idle hN y (fun _ _ => rfl) _))
theorem game_eq' (hN : 0 < N) {s rs} (A : AdvM U G) : ∀ n R h B l l', A.Cn n → l' ⊆ l → Eq' Q N (12 * n) ke o l'
    (hd Q N (gameM P S par ke s rs A R h B l)) fun τ => Hide.real (gameT P S rs (side2 P s (A.fix Q o l τ) R) h B) := by
  have all : ∀ n l D, Par Q N n ke o l (askAll D) := fun _ _ _ => (Par.each (fun _ => .ask) _).bind fun _ => .pure
  have rt : ∀ n l b, Eq' Q N n ke o l (hd Q N (.ret b)) fun _ => .ret b := fun n l b π T => (avgs_const hN _ _).symm
  induction A with
  | out b => intros; exact rt _ _ _
  | ask c k ih => exact fun n R h B l l' c s => Par.ask _ _ fun v => ih v n R h B l l' (c v) s
  | boxV x w D k ih | boxS x w D k ih => exact fun n R h B l l' c s => all _ _ D _ _ fun v => ih n R h _ l l' c s
  | look k ih => exact fun n R h B l l' c s => ih B n R h B l l' (c B) s
  | move m k ih =>
    intro n R h B l l' c s
    simp only [AdvM.fix, side2, gameT, game_cm, gameM]
    refine Par.cm _ _ _ fun cm => ?_
    split; exacts [Par.move m _ _ _ fun r => ih _ n _ _ _ l l' (c _) s, rt _ _ _]
  | dec i c k ih =>
    intro n R h B l l' cn s
    simp only [AdvM.fix, gameM]; split; · exact ih _ n R h B l l' (cn _) s
    intro π T
    simp only [sys, dec, hd, encodek, Option.getD_some, call, i.2, dite_true, E2.inst, if_neg (mt (s ·) ‹_›)]
    exact ih _ n R h B l l' (cn _) s π T
  | field p A x k ih =>
    intro n R h B l l' ⟨n1, cn⟩ s
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine show_idle hN fun r π T => ?_
    simp only [sys, dec, hd, encodek, Option.getD_some, call, E2.inst, E.pure, Pg.pr, ih _ n R h B l l' (cn _) s π T,
      Nat.mul_succ, avgs, AdvM.fix, avg_const hN]
  | entry x k ih =>
    intro n R h B l l' ⟨n1, cn⟩ s
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have a := fun e c π T => ih e n R h B (c :: l) l' (cn e) (fun _ m => .tail _ (s m)) π T
    have b := fun e c π T => ih e n R h B (c :: l) (c :: l') (cn e) (List.cons_subset_cons c s) π T
    refine shows_idle hN _ fun vs e π T => ?_
    simp only [sys, dec, hd, encodek, Option.getD_some]
    have fl : ∀ Θ (F : List Nat → Pg), (∀ e, (F e).pr N true T = avgs N (12 * n) fun τ => pr N true (Hide.real (gameT P S rs
        (side2 P _ ((k e).fix Q o (e.headD 0 :: l) τ) R) h B)) Θ) → (Pg.coin fun e => .coin fun f => .coin fun w4 => .coin fun w6 =>
        .coin fun w1 => .coin fun w2 => .coin fun w3 => .coin fun w5 => .coin fun w7 => .coin fun w8 => .coin fun w9 => .coin fun w10 =>
        F [(Q.enc (Q.gen f).1 e).1, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10]).pr N true T = avgs N (12 * (n + 1)) fun τ =>
        pr N true (Hide.real (gameT P S rs (side2 P ‹Bool› ((AdvM.entry x k).fix Q o l τ) R) h B)) Θ := fun Θ F g => by
      simp only [Pg.pr, g]; rfl
    let K := fun e π l' => ((hd Q N (gameM P S par ke ‹Bool› rs (k e) R h B (e.headD 0 :: l)) π).inst ke o l').pure Q
    unfold call; split
    iterate 2
      exfalso; revert e
      cases q : (x _).bind _; · simp
      simp only [To.terms, Option.bind_eq_some_iff, Option.map_eq_some_iff] at q
      obtain ⟨_, -, _, -, _, -, rfl⟩ := q; simp
    · split
      swap; · simp only [fillE, E2.inst, E.pure, encodek, Option.getD_some]; exact fl _ (K · π l') fun e => a _ _ _ _
      rename_i z _
      simp only [E2.inst, E.pure, encodek, Option.getD_some]; rw [Pg.pr]
      refine (avg_congr fun r _ => fl _ (fun e => K e (update π (.call .co z) (some ((π (.call .co z)).getD r))) (e.headD 0 :: l'))
        fun e => b _ _ _ _).trans ?_
      cases q : π (.call .co z) with
      | some v => simp only [Option.getD_some, avg_const hN]; rw [← q, update_eq_self]
      | none =>
        simp only [Option.getD_none, mer_priv (c := .call .co z), ← avgs_avg]
        exact congrArg _ (funext fun τ => (dropO hN (.call .co z) _ (mer π T) (by simp [mer, q, pub])).symm)
    · simp only [fillE, E2.inst, E.pure, encodek, Option.getD_some]; exact fl _ (K · π l') fun e => a _ _ _ _
theorem ledger_eq (hN : 0 < N) (A : (Fin G → Nat) → AdvM U G) (s) (c : (A ke).Cn n) :
    (((ledger P S Q N par A s ke).inst ke o []).pure Q).pr N true (fun _ => none) =
      avgs N (12 * n) fun τ => pr N true (Hide.real (play P S (((A ke).fix Q o [] τ).side P s))) fun _ => none := by
  refine (Par.each (fun _ => .dec) _ _ _ (fun rs => game_eq' hN (A ke) n _ _ _ [] [] c nofun) _ _).trans ?_
  rw [show mer (fun _ => none) (fun _ => none) = fun _ => none from funext fun c => by unfold mer; cases pub c <;> rfl]; rfl
end PrunedLedger.MemoHops
