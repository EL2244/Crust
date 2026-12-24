import CommitFirst.ProverFollowing
import CommitFirst.HonestEncoders
/-! An honest prover as a program: nonce search, the chance that it gives up, its calls. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F D4)
open SampledLists UniformProbability
attribute [local irreducible] Pr
variable {α β : Type}
theorem dep_le : ∀ {p : OP β} {n k}, p.Dep n → n ≤ k → p.Dep k
  | .ret _, _, _, _, _ => trivial
  | .ask .., _, _, h, l => ⟨h.1.trans_le l, fun c => dep_le (h.2 c) (by omega)⟩
theorem dep_bind {f : α → OP β} {b} (g : ∀ a, (f a).Dep b) : ∀ {p : OP α} {a}, p.Dep a → (p.bind f).Dep (a + b)
  | .ret _, _, _ => dep_le (g _) (by omega)
  | .ask .., _, h => ⟨by have := h.1; omega, fun c => dep_le (dep_bind g (h.2 c)) (by have := h.1; omega)⟩
theorem dep_walk {k : Out → OP β} {b} (g : ∀ a, (k a).Dep b) : ∀ l o, (walk k l o).Dep (l.length + b)
  | [], _ => dep_le (g _) (by omega)
  | _ :: l, _ => ⟨by simp, fun c => dep_le (dep_walk g l c) (by simp)⟩
theorem dep_sqz {k : List Out → OP β} {b st} (g : ∀ a, (k a).Dep b) : ∀ l a, (sqz st k l a).Dep (l.length + b)
  | [], _ => dep_le (g _) (by omega)
  | _ :: l, _ => ⟨by simp, fun c => dep_le (dep_sqz g l _) (by simp)⟩
/-- the order of the chain's tags; 0 off the chain -/
def rkN (t : ℕ) : ℕ := if t / 2 ^ 44 % 16 = 1 then (2 * (t / 2 ^ 32 % 4096) + t / 2 ^ 52 % 4) * 2 ^ 32 + t % 2 ^ 32 + 1 else 0
def rk (t : UInt64) : ℕ := rkN t.toNat
theorem rk_tg (a k j i u) : rk (tg a k j i u) = if k % 16 = 1 then (2 * (j % 4096) + u % 4) * 2 ^ 32 + i % 2 ^ 32 + 1 else 0 := by
  have := tg_nat a k j i u
  unfold rk; generalize (tg a k j i u).toNat = t at *
  have h : t / 2 ^ 44 % 16 = k % 16 ∧ t / 2 ^ 32 % 4096 = j % 4096 ∧ t / 2 ^ 52 % 4 = u % 4 ∧ t % 2 ^ 32 = i % 2 ^ 32 := by omega
  rw [← h.1, ← h.2.1, ← h.2.2.1, ← h.2.2.2, rkN]
attribute [local irreducible] rk tg
def Old (b : ℕ) : OP α → Prop
  | .ret _ => True
  | .ask z k => (¬ sqT z.t ∧ rk z.t ≤ b) ∧ ∀ o, Old b (k o)
theorem Old.bind {b} {f : α → OP β} (g : ∀ a, Old b (f a)) : ∀ {p : OP α}, Old b p → Old b (p.bind f)
  | .ret _, _ => g _
  | .ask .., h => ⟨h.1, fun o => Old.bind g (h.2 o)⟩
theorem old_walk {k : Out → OP β} {b} (g : ∀ a, Old b (k a)) : ∀ l o, (∀ x ∈ l, ¬ sqT x.1 ∧ rk x.1 ≤ b) → Old b (walk k l o)
  | [], _, _ => g _
  | _ :: l, _, h => ⟨h _ (.head _), fun c => old_walk g l c fun x m => h x (.tail _ m)⟩
/-- whatever was answered up to rank b, with n tries left of N: p gives up with chance ≤ ε -/
def BB (N b n : ℕ) (p : OP (Option α)) (ε : ℚ) : Prop := ∀ L K A, (∀ z ∈ L, rk z.t ≤ b) → K.length + n ≤ N →
  Pr (fun ω => p.run (mix (ov L K A ω)) = none) ≤ ε
variable {N b n : ℕ} {ε : ℚ}
theorem BB.mono {p : OP (Option α)} {b' n' ε'} (h : BB N b n p ε) (x : b' ≤ b) (y : n ≤ n') (z : ε ≤ ε') : BB N b' n' p ε' :=
  fun L K A u v => (h L K A (fun z m => (u z m).trans x) (by omega)).trans z
theorem BB.old {f : α → OP (Option β)} (e : 0 ≤ ε) (g : ∀ a, BB N b n (f a) ε) : ∀ {p : OP α}, Old b p → BB N b n (p.bind f) ε
  | .ret _, _ => g _
  | .ask z k, h => fun L K A u v => by
    have s : ¬ z.sq := fun s => h.1.1 s.1
    simp only [OP.bind, OP.run]
    by_cases m : z ∈ L
    · simp only [show ∀ ω, mix (ov L K A ω) z = A.1 z from fun ω => by rw [mix, dif_neg s]; exact if_pos m]
      exact BB.old e g (h.2 _) L K A u v
    rw [key z]
    refine (Ex_mono fun o => ?_).trans (Ex_const_le e)
    simp only [ov1 m, show ∀ ω, mix (ov (z :: L) K (Function.update A.1 z o, A.2) ω) z = o from fun ω => by simp [mix, s, ov]]
    exact BB.old e g (h.2 _) _ K _ (List.forall_mem_cons.2 ⟨h.1.2, u⟩) v
theorem BB.one {z : In} {tags : List UInt64} {k : Out → List Out → OP (Option α)} {bad : Cell → Prop} {δ ρ : ℚ} (s : ¬ sqT z.t) (r : b < rk z.t) (t : ∀ x ∈ tags, sqT x) (e : 0 ≤ ε) (d : 0 ≤ δ) (p : Pr bad ≤ ρ)
    (h : ∀ c : Cell, BB N (rk z.t) n (k c.1 (tags.map (sqv c.2))) (ε + δ) ∧ (¬ bad c → BB N (rk z.t) n (k c.1 (tags.map (sqv c.2))) ε)) :
    BB N b (n + 1) (.ask z fun o => sqz o.d (k o) tags []) (N / 2 ^ 256 + ε + δ * ρ) := fun L K A u v => by
  classical
  have s : ¬ z.sq := fun x => s x.1
  have m : z ∉ L := fun m => (u z m).not_gt r
  rw [key z]
  refine (Ex_mono (g := fun o => ((if o.d ∈ K then 1 else 0) + ε) + δ * Ex fun y => if bad (o, y) then 1 else 0) fun o => ?_).trans ?_
  · have n0 : 0 ≤ δ * Ex fun y => if bad (o, y) then (1 : ℚ) else 0 := by rw [← Pr_eq_Ex]; exact mul_nonneg d (Pr_nonneg _)
    split <;> rename_i x
    · exact (Pr_le_one _).trans (by linarith)
    rw [zero_add, ← Pr_equiv (.prodComm _ _), key o.d, ← Ex_mul]
    refine (Ex_mono (g := fun y => ε + δ * if bad (o, y) then 1 else 0) fun y => ?_).trans (by rw [Ex_add]; gcongr; exact Ex_const_le e)
    rw [← Pr_equiv (.prodComm _ _)]
    have : BB N (rk z.t) n (k o (tags.map (sqv y))) (ε + δ * if bad (o, y) then 1 else 0) := by
      split; exacts [by simpa using (h (o, y)).1, by simpa using (h (o, y)).2 ‹_›]
    refine le_trans (le_of_eq (congrArg _ (funext fun ω => ?_))) (this (z :: L) (o.d :: K) (Function.update A.1 z o, Function.update A.2 o.d y)
      (List.forall_mem_cons.2 ⟨le_rfl, fun z m => (u z m).trans r.le⟩) (by simp; omega))
    show (OP.run (mix (ov L K A (Function.update ω.1 z o, Function.update ω.2 o.d y))) _ = _) = _
    rw [show ov L K A _ = _ from (ov1 m (ω.1, _) o).trans (ov2 x ω y), OP.run, show mix _ z = o by simp [mix, s, ov], (sqz_run (L := []) ..).1,
      List.map_congr_left (g := sqv y) fun a m => by simp [mix, In.sq, sqv, t a m, ov]]
    rfl
  · rw [Ex_add, Ex_add, Ex_mul, ← Ex_prod fun c => if bad c then 1 else 0, ← Pr_eq_Ex bad]
    have h1 := Pr_hit K
    rw [Pr_eq_Ex] at h1
    gcongr
    exacts [le_trans (by convert h1) (by gcongr; omega), Ex_const_le e]
theorem BB.run {p : OP (Option α)} (h : BB N b N p ε) : Pr (fun G => p.run G = none) ≤ ε := by
  have i : Function.Involutive fun ω : Om => ((mix ω, fun k t => ω.1 ⟨t.1, k, fil 0, fil 8⟩) : Om) := fun ω => Prod.ext (funext fun z => by
    by_cases s : z.sq
    · obtain ⟨t, c, l, r⟩ := z; obtain ⟨_, rfl, rfl⟩ := id s; exact dif_pos s
    · simp [mix, s]) (funext₂ fun k t => dif_pos ⟨t.2, rfl, rfl⟩)
  refine le_trans (le_of_eq ?_) (h [] [] default nofun (by simp))
  rw [show (fun ω => p.run (mix (ov [] [] default ω)) = none) = fun ω => p.run (mix ω) = none from by simp [ov], Pr_bij i.bijective fun ω => p.run ω.1 = none]
  exact (Pr_1 _).symm
section
variable (z : ℕ → In) (tags : List UInt64) (ok : Out → List Out → Prop) (k : ℕ → Out → List Out → OP (Option α))
open Classical in
/-- T nonces from i on -/
noncomputable def tries : ℕ → ℕ → OP (Option α)
  | 0, _ => .ret none
  | T + 1, i => .ask (z i) fun o => sqz o.d (fun q => if ok o q then k i o q else tries T (i + 1)) tags []
variable {z tags ok k}
theorem tries_dep {d} (h : ∀ i o q, (k i o q).Dep d) : ∀ T i, (tries z tags ok k T i).Dep (T * (tags.length + 1) + d)
  | 0, _ => trivial
  | T + 1, i => ⟨by positivity, fun o => dep_le (dep_sqz (b := T * (tags.length + 1) + d) (fun q => by
      split; exacts [dep_le (h ..) (by omega), tries_dep h T _]) _ _) (by rw [add_mul]; omega)⟩
theorem tries_run {G a} : ∀ T i, (tries z tags ok k T i).run G = some a → ∃ j < i + T, let q := tags.map fun t => G ⟨t, (G (z j)).d, fil 0, fil 8⟩
    ok (G (z j)) q ∧ (k j (G (z j)) q).run G = some a
  | 0, _, h => nomatch h
  | T + 1, i, h => by
    rw [tries, OP.run, (sqz_run (L := []) ..).1] at h
    split at h
    exacts [⟨i, by omega, ‹_›, h⟩, (tries_run T _ h).imp fun j x => ⟨by omega, x.2⟩]
theorem tries_bb {ρ M} (t : ∀ x ∈ tags, sqT x) (e : 0 ≤ ε) (p : Pr (fun c : Cell => ¬ ok c.1 (tags.map (sqv c.2))) ≤ ρ) (hz : ∀ i < M, ¬ sqT (z i).t ∧ rk (z i).t = b + i + 1)
    (h : ∀ i o q, BB N (b + M) n (k i o q) ε) : ∀ T i, i + T ≤ M → BB N (b + i) (n + T) (tries z tags ok k T i) (T * (N / 2 ^ 256) + ε + ρ ^ T)
  | 0, _, _ => fun _ _ _ _ _ => (Pr_le_one _).trans (by simpa)
  | T + 1, i, l => by
    have r0 := (Pr_nonneg _).trans p
    have y := hz i (by omega)
    have g := fun o q => (h i o q).mono (b' := b + i + 1) (n' := n + T) (ε' := T * (N / 2 ^ 256) + ε) (by omega) (by omega) (le_add_of_nonneg_left (by positivity))
    refine (BB.one (ε := T * (N / 2 ^ 256) + ε) (δ := ρ ^ T) y.1 (by omega) t (by positivity) (by positivity) p fun c => ?_).mono le_rfl le_rfl (le_of_eq (by push_cast; ring))
    rw [y.2]
    refine ⟨?_, fun x => by rw [if_pos (not_not.1 x)]; exact g _ _⟩
    split; exacts [(g _ _).mono le_rfl le_rfl (le_add_of_nonneg_right (by positivity)), tries_bb t e p hz h T (i + 1) (by omega)]
end
theorem wk_app (G : In → Out) (x : Bl) : ∀ l o, wk G (l ++ [x]) o = G ⟨x.1, (wk G l o).d, x.2.1, x.2.2⟩
  | [], _ => rfl
  | _ :: l, _ => wk_app G x l _
/-- a try fails with chance ≤ 1 - (1 - β) 2^-g -/
theorem try_pr {lane} {r : Rs} (h : r.ok) (s) {p : A → Prop} {β : ℚ} (hp : Pr (fun x : r.Co => ¬ p (.ofFn x)) ≤ β) :
    Pr (fun c : Cell => ¬ (low r.g c.1.e.c ∧ p (coins r c.1 ((r.tags lane s).map (sqv c.2))))) ≤ 1 - (1 - β) / 2 ^ r.g := by
  have a : Pr (fun c : Cell => ¬ low r.g c.1.e.c) ≤ 1 - 1 / 2 ^ r.g := by
    rw [Pr_1 fun o : Out => ¬ low r.g o.e.c]
    refine (((Bal.bij eO4.bijective).comp (.one 3)).comp (g := (·.lo)) (fun q => (Pr_equiv eF fun c => q c.1).le.trans (TerminalLayers.Pr_fst q)) fun a => ¬ low r.g a).trans ?_
    obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le h.2.2
    classical
    have c := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun a : UInt64 => low r.g a = true
    have l : ∀ j < 2 ^ k, (UInt64.ofNat (2 ^ r.g * j)).toNat = 2 ^ r.g * j := fun j x =>
      UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by rw [e, pow_add]; gcongr)
    have d := Finset.card_le_card_of_injOn (s := .range (2 ^ k)) (t := Finset.univ.filter fun a : UInt64 => low r.g a = true) (fun j => .ofNat (2 ^ r.g * j))
      (fun j x => by simp [low, l j (by simpa using x), -UInt64.ofNat_mul, -UInt64.toNat_ofNat']) fun i x j y w => by
        have := congrArg UInt64.toNat w
        rw [l i (by simpa using x), l j (by simpa using y)] at this; simpa using this
    rw [Finset.card_range] at d
    rw [Finset.card_univ, card64] at c
    unfold Pr
    rw [card64, div_le_iff₀ (by positivity), show (1 - 1 / 2 ^ r.g) * ((2 ^ 64 : ℕ) : ℚ) = (2 ^ 64 : ℕ) - (2 ^ k : ℕ) by rw [e]; push_cast; field_simp; ring, le_sub_iff_add_le]
    norm_cast
    convert (Nat.add_le_add_left d _).trans_eq ((add_comm _ _).trans c)
  refine (Pr_mono fun c x => ?_).trans ((PinProtocolCounts.Pr_or a ((coin_pr (lane := lane) h s fun c => ¬ p c).trans (div_le_div_of_nonneg_right hp (by positivity)))).trans (le_of_eq (by ring)))
  tauto
/-- a round as played -/
structure Pl' where (r : Rs) (m : Ln) (nn : ℕ) (nm : ℕ → Tm) (st : D4) (c : A)
def sumL {γ : Type} [Add γ] [Zero γ] (f : Rs → ℕ → γ) : List Rs → ℕ → γ
  | [], _ => 0
  | r :: l, i => f r i + sumL f l (i + 1)
variable (lane : ℕ) (cm : ℕ → (ℕ → Tm) → OP Ln) (T D : ℕ → ℕ) (ok : ℕ → A → Prop) (be : ℕ → ℚ) (hc : ∀ i nm b, Old b (cm i nm) ∧ (cm i nm).Dep (D i))
include hc
/-- cm i = the program that commits in round i, T i nonces, ok i = coins the prover keeps -/
theorem prover : ∀ l i s P, HW l i P → s + (l.map (·.k)).sum ≤ 4096 →
    (∀ j r, l[j]? = some r → r.ok ∧ T (i + j) ≤ 2 ^ 32 ∧ Pr (fun x : r.Co => ¬ ok (i + j) (.ofFn x)) ≤ be (i + j)) → ∀ st, ∃ p : OP (Option (List Pl')),
    p.Dep (sumL (fun r i => D i + (2 * r.k + T i * (3 + 3 * ((r.n + 9) / 10)))) l i) ∧
    BB N (2 * s * 2 ^ 32) (sumL (fun _ => T) l i) p (sumL (fun r i => T i * (N / 2 ^ 256) + (1 - (1 - be i) / 2 ^ r.g) ^ T i) l i) ∧
    ∀ G a, p.run G = some a → a.map (·.r) = l ∧ chP G lane (a.map fun x => (x.r, x.m, x.nn)) s st = some (a.map fun x => (x.st, x.c)) ∧
      (∀ j x, a[j]? = some x → ok (i + j) x.c ∧ x.nn < T (i + j) ∧ if x.r.cm then x.m = (cm (i + j) x.nm).run G else x.m.size = x.r.w) ∧
      ∀ τ, (∀ j x, a[j]? = some x → At τ (i + j) x.m x.nm x.c) → P τ
  | [], _, _, _, h, _, _, _ => ⟨.ret (some []), trivial, fun _ _ _ _ _ => (Pr_false nofun).le, by rintro G _ ⟨⟩; exact ⟨rfl, rfl, nofun, fun τ _ => h τ⟩⟩
  | r :: l, i, s, P, ⟨m, nm, hm, h⟩, hs, hr, st => by
    simp only [List.map_cons, List.sum_cons] at hs
    choose p p1 p2 p3 using fun x => prover l (i + 1) (s + r.k) _ (h x) (by omega) fun j r e => by simpa only [Nat.add_assoc, Nat.add_comm 1] using hr (j + 1) r e
    obtain ⟨r1, r2, r3⟩ := hr 0 r rfl
    rw [Nat.add_zero] at r2 r3
    obtain ⟨k, hk⟩ : ∃ k, r.k = k + 1 := ⟨r.k - 1, by have := k_pos r; omega⟩
    let bl := fun (m : Ln) nn h => (tg lane 1 (s + h / 2) nn (h % 2), d4 (pad m (16 * r.k)) (8 * h), d4 (pad m (16 * r.k)) (8 * h + 4))
    let co : Out → List Out → r.Co := fun o q j => (coins r o q)[j.1]!
    have ec : ∀ o q, Array.ofFn (co o q) = coins r o q := fun o q => congrArg _ (funext fun j => by simp [co, coins])
    have e0 := (Pr_nonneg _).trans (try_pr (lane := lane) r1 (s + r.k) r3)
    refine ⟨(if r.cm then cm i nm else .ret m).bind fun m => (walk .ret ((List.range (2 * k + 1)).map (bl m 0)) ⟨st, {}⟩).bind fun o0 =>
      tries (fun n => ⟨(bl m n (2 * k + 1)).1, o0.d, (bl m n (2 * k + 1)).2.1, (bl m n (2 * k + 1)).2.2⟩) (r.tags lane (s + r.k)) (fun o q => low r.g o.e.c ∧ ok i (coins r o q))
        (fun n o q => (p (co o q) o.d).bind fun a => .ret (a.map (⟨r, m, n, nm, o.d, coins r o q⟩ :: ·))) (T i) 0, ?_, ?_, fun G a e => ?_⟩
    · refine dep_le (dep_bind (a := D i) (fun m => dep_bind (a := 2 * r.k) (fun _ => tries_dep (fun _ _ _ => dep_bind (b := 0) (fun _ => by exact trivial) (p1 _ _)) _ _)
        (dep_le (dep_walk (b := 0) (fun _ => by exact trivial) _ _) (by simp; omega))) (by split; exacts [(hc _ _ 0).2, trivial])) (le_of_eq ?_)
      simp only [sumL, Rs.tags, List.length_map, List.length_range]; ring
    · by_cases y : sumL (fun _ => T) l (i + 1) ≤ N; swap; · exact fun _ _ _ _ v => absurd v (by rw [sumL]; omega)
      have e1 := (Pr_nonneg _).trans (p2 (co default []) st [] [] default nofun (by simpa))
      refine BB.mono (b := (2 * (s + k) + 1) * 2 ^ 32 + 0) (n := sumL (fun _ => T) l (i + 1) + T i) (BB.old (by positivity) (fun m => BB.old (by positivity) (fun o0 => tries_bb (M := 2 ^ 32) (fun x y => ?_) e1
        (try_pr r1 _ r3) (fun n y => ?_) (fun n o q L K A u v => ?_) _ 0 (by omega)) (old_walk (fun _ => by exact trivial) _ _ ?_)) (by split; exacts [(hc ..).1, trivial]))
        (by omega) (by rw [sumL]; omega) (le_of_eq (add_right_comm _ _ _))
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 y; exact tag_sq r1 _ _
      · simp only [bl, tg_sq, rk_tg, if_true]; omega
      · refine le_trans (Pr_mono fun ω x => ?_) (p2 (co o q) o.d L K A (fun z m => (u z m).trans (by omega)) v)
        rw [run_bind] at x; exact Option.map_eq_none_iff.1 x
      · simp only [bl, List.forall_mem_map, List.mem_range, tg_sq, rk_tg, if_true]; omega
    rw [run_bind, run_bind, walk_run] at e
    generalize hm' : OP.run G (if r.cm then cm i nm else .ret m) = m' at e
    obtain ⟨n, n1, n2, n3⟩ := tries_run _ _ e
    have w : wk G (r.blks lane s m' n) ⟨st, {}⟩ = _ := (congrArg (wk G · _) (by
      rw [Rs.blks, show 2 * r.k = 2 * k + 1 + 1 by omega, List.range_succ, List.map_append, List.map_singleton, if_pos rfl]
      exact congrArg (· ++ _) (List.map_congr_left fun h y => by rw [if_neg (by have := List.mem_range.1 y; omega)]))).trans (wk_app G (bl m' n (2 * k + 1)) ((List.range (2 * k + 1)).map (bl m' 0)) _)
    rw [run_bind] at n3
    obtain ⟨a, y, rfl⟩ := Option.map_eq_some_iff.1 n3
    obtain ⟨q1, q2, q3, q4⟩ := p3 _ _ G a y
    refine ⟨congrArg _ q1, by rw [List.map_cons, chP, w]; exact (if_pos n2.1).trans (congrArg _ q2), fun j x u => ?_, fun τ u => q4 τ (fun j x v => by
      simpa only [Nat.add_assoc, Nat.add_comm 1] using u (j + 1) x v) ?_⟩
    · cases j with
      | zero => cases u; refine ⟨n2.2, by simpa using n1, ?_⟩; dsimp only; rw [← hm']; split; exacts [rfl, hm]
      | succ j => simpa only [Nat.add_assoc, Nat.add_comm 1] using q3 j x u
    · have := u 0 _ rfl
      exact ⟨fun c => this.1.trans (by rw [← hm', c]; rfl), this.2.1, this.2.2.trans (ec _ _).symm⟩
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.prover
