import Vrf.Hash.Signed.Proof.Games
import Vrf.Hash.Signed.Statement.Life
/-! The total of an owner's hashes, by a count that falls with each slot and each key. -/
noncomputable section
namespace Vrf.Hash.Signed
open Classical Common Common.Prog Quantum Clock Lottery
variable {I X Q Msg Pk Aux α β : Type} {R : Q → Type} {s : Shape}
section
variable {S : Side I X} {hash : X → Prog Q R Node} {o : Q → Bool} {left : S.σ → ℕ → Prop} (c : ∀ x, Law.Calls o (hash x) 1)
  (k : ∀ c u m, left u m → Law.Spends (fun _ => true) (S.answer c u) m fun y j => left y.2 j)
include c
theorem spends_via {p : Calls X α} {n n' d : ℕ} {P : α → ℕ → Prop} (h : Law.Spends (fun _ => true) p n P) (l : n + d ≤ n') :
    Law.Spends o (p.via hash) n' fun a m => ∃ j, P a j ∧ j + d ≤ m := by
  induction p generalizing n n' with
  | ret a => exact ⟨n, h, l⟩
  | draw q f ih => exact fun b hb => ih b (h b hb) l
  | ask x f ih =>
    have : 1 ≤ n := h.1
    exact Law.spends_bind.2 (Law.spends_of_calls (c x) (by omega) fun r m hm => ih r (h.2 r) (by show n - 1 + d ≤ m; omega))
include k
theorem own' {p : Prog (Q ⊕ S.Ask) (Two R S.Reply) α} {m n u} (t : left u m) (l : m ≤ n) :
    Law.Own (Sum.elim o fun _ => false) o (S.inside (α := α) hash).host p u n := by
  induction p generalizing m n u with
  | ret a => trivial
  | draw q f ih => exact fun x hx => ih x t l
  | ask x f ih =>
    show @ite Prop _ _ _ _
    rcases x with x | x
    · split_ifs with w
      · exact fun y => ih y t l
      · have w : o x = false := by simpa using w
        exact ⟨by simp [w], fun y => ih y t (by simpa [w] using l)⟩
    · rw [if_neg (by simp)]
      exact (spends_via c (d := 0) (k x u m t) l).imp fun y j ⟨i, a, b⟩ => ih y.1 a b
theorem served' {p : Prog (Q ⊕ S.Ask) (Two R S.Reply) α} {m h n u} (t : left u m) (a : Law.Calls (Sum.elim o fun _ => false) p h)
    (l : m + h ≤ n) : Law.Calls o (p.serve (S.inside (α := α) hash).host u) n := by
  induction p generalizing m h n u with
  | ret a => trivial
  | draw q f ih => exact fun x hx => ih x t (a x hx) l
  | ask x f ih =>
    rcases x with x | x
    · exact ⟨a.1.trans (by omega), fun y => ih y t (a.2 y) (by have := a.1; simp at this ⊢; omega)⟩
    · exact Law.calls_bind.2 ((spends_via c (d := h) (k x u m t) l).imp fun y j ⟨i, b, e⟩ => ih y.1 b (a.2 y.1) (by simpa using e))
end
theorem lasts {S : Side I X} {a l} (hc : S.Lasts a l) : Absorbed S (a + l) 0 := fun Q α R hash A o q d h r c => by
  obtain ⟨left, f, k⟩ := hc
  have first i (n) : Law.Spends o ((S.inside (α := α) hash).first i) (a + n) fun y m => n ≤ m ∧ left y.2 l :=
    Law.spends_map.2 (spends (calls_hash c (f i).1) (Lottery.leaves_via (f i).2 _) (Nat.le_add_right ..)
      fun z m t hm => ⟨by omega, t⟩)
  refine ⟨fun u i => ?_, fun ⟨⟨B, cap, same⟩, u⟩ => ?_⟩
  · refine Law.calls_bind.2 ?_
    rw [show h + (a + l) + 0 * r = a + (l + h) by omega]
    exact (first i _).imp fun y m t =>
      Law.calls_mono (calls_seq (b := 0) (served' c k t.2 (u _).1 le_rfl) fun _ => (trivial : Law.Calls o (pure _) 0)) t.1
  · have p : Qrom.Played _ _ 1 q d h A := ((Qrom.playing.1 _ _ _ _ _ _ 1 q d h).2.2.2.2 _
      ((Qrom.playing.1 _ _ _ _ _ _ 1 q d h).1 B _ cap (fun _ x => x) fun _ x => x)).2.1 _ id A same
    obtain ⟨C, m, s⟩ := Qrom.playing.2.1 _ _ _ _ _ _ _ _ A (S.inside hash) _ _ o o 1 q d h 1 a l 0 p
      (fun x s hx => by
        rcases x with x | x
        exacts [⟨call x, by rw [if_pos hx]; exact reads hx, rfl⟩, by cases hx])
      (fun i => (first i 0).imp fun y _ t => own' c k t.2 le_rfl) fun _ _ => trivial
    exact ⟨C, ⟨m.1, fun i => (m.2 i).mono (fun _ u => u.plain) le_rfl le_rfl (by omega)⟩, s⟩
theorem lifeBeside : LifeBeside := fun _ _ _ _ T f _ _ _ _ E pk hc => ⟨noFork' T f E pk (lasts hc), unbiased' T f E pk (lasts hc)⟩

/-- The keys that the owner holds or has yet to enter, and the price of trying one. -/
def ahead (u : State s) : ℕ := u.keys.length + s.m * (2 ^ (s.h - s.a) - u.now / s.w)
def per (s : Shape) : ℕ := s.tries + s.c.v * s.c.L + 2 ^ s.g
section
variable {H : Clock.Point s Msg → Calls X Node} (h : ∀ x, (C X).le (H x) 1)
include h
theorem tick_ahead {u : State s} (f : Few u) : Good (fun v => Few v ∧ ahead v ≤ ahead u) (2 * s.m + 1) (tick H u) := by
  have up : s.m * (2 ^ (s.h - s.a) - (u.now + 1) / s.w) ≤ s.m * (2 ^ (s.h - s.a) - u.now / s.w) :=
    Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.div_le_div_right (Nat.le_succ _)) _)
  unfold tick; split_ifs with a b
  · exact ⟨trivial, Nat.zero_le _, by unfold ahead; simp only [List.length_nil]; omega⟩
  · have e : (u.now + 1) / s.w = u.now / s.w + 1 := Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero b)
    have l : u.now / s.w < 2 ^ (s.h - s.a) := (Nat.div_lt_iff_lt_mul s.hw.1).2 (by unfold Shape.N at a; omega)
    refine .mono (.bind (.of (h _)) fun _ _ => .bind (b := 0) (.mapM (cost_entry h _ _) _) fun _ w =>
      ⟨trivial, w.le.trans (by simp), ?_⟩) (by simp; omega)
    unfold ahead; dsimp only
    rw [w, List.length_finRange, Nat.mul_div_cancel _ s.hw.1, e, ← Nat.one_mul s.m, Nat.mul_comm 1, Nat.mul_one,
      show 2 ^ (s.h - s.a) - u.now / s.w = 2 ^ (s.h - s.a) - (u.now / s.w + 1) + 1 by omega, Nat.mul_succ]
    omega
  · exact .mono (.bind (b := 0) (.mapM (a := 1 * 1) (fun e => (C X).bind_pure (cost_ticks _ h ..)) _) fun _ e =>
      ⟨trivial, e.le.trans f, by unfold ahead; dsimp only; omega⟩) (by have : u.keys.length ≤ s.m := f; omega)
theorem spend_pays (u m l) {n B : ℕ} (a : l.length * per s + B ≤ n) :
    Law.Spends (fun _ => true) (spend H u m l) n fun r j => r.2.length ≤ l.length ∧ r.2.length * per s + B ≤ j := by
  induction l generalizing n with
  | nil => exact ⟨le_rfl, a⟩
  | cons e l ih =>
    rw [List.length_cons, Nat.succ_mul] at a
    have p : per s = s.tries + s.c.v * s.c.L + 2 ^ s.g := rfl
    have := Nat.two_pow_pos s.g
    have := Nat.zero_le (s.c.v * s.c.L)
    refine Law.spends_bind.2 (Law.spends_of_calls (cost_least (C X) h ..) (by omega) fun o j hj => ?_)
    cases o with
    | none => exact (ih (by omega)).imp fun r i b => ⟨b.1.trans (Nat.le_succ _), b.2⟩
    | some d =>
      refine Law.spends_bind.2 (Law.spends_of_calls (cost_values (C X) h ..) (by omega) fun _ i hi => Law.spends_bind.2
        (Law.spends_of_calls (k := 2 ^ s.g) ((C X).mono ((C X).siblings (fun _ _ _ _ => cost_short _ h _) (fun _ => (C X).pure _) ..)
          (by simp)) (by omega) fun _ i' hi' => ⟨Nat.le_succ _, ?_⟩))
      show l.length * per s + B ≤ i'
      omega
end
/-- The hashes that an owner may still make. -/
def owed {Msg' : Type} {H : Clock.Point s Msg' → Calls X Node} {T : Mount s X Msg Msg'} (τ : (clocked H T).Time) : ℕ :=
  (s.N - τ.now) * (2 * s.m + 1) + ahead τ.st * per s
theorem answer_pays {Msg' : Type} {H : Clock.Point s Msg' → Calls X Node} {T : Mount s X Msg Msg'} (h : ∀ x, (C X).le (H x) 1)
    (x) (τ : (clocked H T).Time) (f : Few τ.st) {n B : ℕ} (a : owed τ + B ≤ n) :
    Law.Spends (fun _ => true) ((clocked H T).answer x τ) n fun r j => Few r.2.st ∧ owed r.2 + B ≤ j := by
  have step (w : ¬ (τ.stolen ∨ s.N ≤ τ.now)) : (s.N - τ.now) * (2 * s.m + 1) = (s.N - (τ.now + 1)) * (2 * s.m + 1) + (2 * s.m + 1) := by
    rw [← Nat.succ_mul]; congr 1; have := not_or.1 w; omega
  unfold owed at a ⊢
  rcases x with m | _ | _
  · simp only [Evolving.answer]; split_ifs with w
    · exact ⟨f, a⟩
    have e := step w
    refine Law.spends_map.2 (Law.spends_bind.2 ((spend_pays h τ.st _ τ.st.keys
      (B := (s.N - τ.now) * (2 * s.m + 1) + s.m * (2 ^ (s.h - s.a) - τ.st.now / s.w) * per s + B)
      (by unfold ahead at a; rw [add_mul] at a; omega)).imp fun r j b => Law.spends_map.2 ?_))
    have f' : Few (⟨τ.st.now, τ.st.next, r.2, τ.st.leaves⟩ : State s) := b.1.trans f
    have v : ahead (⟨τ.st.now, τ.st.next, r.2, τ.st.leaves⟩ : State s) * per s = r.2.length * per s + s.m * (2 ^ (s.h - s.a) - τ.st.now / s.w) * per s := add_mul ..
    have b := b.2
    dsimp only
    split_ifs with y
    · have g := tick_ahead h f'
      refine spends g.1 g.2 (by omega) fun u i t hi => ⟨t.1, ?_⟩
      have := Nat.mul_le_mul_right (per s) t.2
      dsimp only; omega
    · exact ⟨f', by dsimp only; omega⟩
  · simp only [Evolving.answer]; split_ifs with w
    · exact ⟨f, a⟩
    have e := step w
    have g := tick_ahead h f
    refine Law.spends_map.2 (spends g.1 g.2 (by omega) fun u i t hi => ⟨t.1, ?_⟩)
    have := Nat.mul_le_mul_right (per s) t.2
    dsimp only; omega
  · exact ⟨f, a⟩
theorem sum_update {n : ℕ} {γ : Fin n → Type} (F : (u : Fin n) → γ u → ℕ) (z : (u : Fin n) → γ u) (j) (r : γ j) :
    ∑ u, F u (Function.update z j r u) = F j r + ∑ u ∈ Finset.univ.erase j, F u (z u) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
  exact congrArg _ (Finset.sum_congr rfl fun u hu => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)])
theorem lifePriced : LifePriced := fun I X Msg Pk Aux s n c e other pk ho => by
  have h u x : (C X).le (oracle (e u) x) 1 := calls_call (R := fun _ : X => Node) (fun _ => true) (e u x)
  refine ⟨fun z m => (∀ u, Few (z.2 u).st) ∧ ∑ u, owed (z.2 u) ≤ m, fun i => ?_, fun x z m ⟨f, a⟩ => ?_⟩
  · refine Good.map (Good.map (Good.every (P := fun _ y => Few y.2.st) fun u => Good.map (P := (Few ·.2)) ?_ fun _ a => a)
      fun _ a => a) fun y a => ⟨a, ?_⟩
    · exact .mono (.bind (.of (a := 0) fun _ _ => trivial) fun x _ => .bind (good_keygen (h u) x) fun k a =>
        .bind (b := 0) (.of ((C X).map _ (ho i u))) fun _ _ => ⟨trivial, a⟩) (by omega)
    · refine (Finset.sum_le_card_nsmul _ _ (life s) fun u _ => ?_).trans (by simp)
      exact add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le ..))
        (Nat.mul_le_mul_right _ (add_le_add (a u) (Nat.mul_le_mul_left _ (Nat.sub_le ..))))
  · have up j x : Law.Spends (fun _ => true) ((clocked (Msg := Msg) (oracle (e j)) (.listed (other z.1 j) pk)).answer x (z.2 j)) m
        fun r i => (∀ u, Few (Function.update z.2 j r.2 u).st) ∧ ∑ u, owed (Function.update z.2 j r.2 u) ≤ i :=
      (answer_pays (h j) x (z.2 j) (f j) (B := ∑ u ∈ Finset.univ.erase j, owed (z.2 u))
        (by rw [Finset.add_sum_erase _ (fun u => owed (z.2 u)) (Finset.mem_univ j)]; exact a)).imp fun r i b =>
        ⟨fun u => by
          by_cases w : u = j
          · subst w; erw [Function.update_self]; exact b.1
          · erw [Function.update_of_ne w]; exact f u,
        (sum_update (fun _ τ => owed τ) z.2 j r.2).trans_le b.2⟩
    rcases x with ⟨j, m | _ | _⟩ <;> exact Law.spends_map.2 (Law.spends_map.2 (up j _))
theorem Side.Lasts.mono {S : Side I X} {a a' l} (h : S.Lasts a l) (u : a ≤ a') : S.Lasts a' l :=
  let ⟨r, x, y⟩ := h
  ⟨r, fun i => ⟨Law.calls_mono (x i).1 u, (x i).2⟩, y⟩
theorem lifePrice : life (eights 13) = 185761792 := by decide +kernel
theorem lifePage : LifePage := fun X Msg Pk f E pk n ρ => by
  have := replies (n := n) (Msg := Msg) (eights 13)
  intro S
  have hc : S.Lasts (n * (2 ^ 28 - 185761792)) (n * 185761792) := lifePrice ▸
    (lifePriced _ _ _ _ _ _ n oneBeacon.makes _ _ _ fun _ _ x _ => by
      exact calls_seq (p := ChainTree.key ..) (b := 0) (oneBeacon.plain_key f x).calls fun _ => trivial).mono
      (Nat.mul_le_mul_left _ (by rw [prices.1]; decide))
  have b := lifeBeside X Msg Pk _ oneBeacon f _ _ S E pk hc
  rw [show n * (2 ^ 28 - 185761792) + n * 185761792 = n * 2 ^ 28 by omega] at b
  refine ⟨b.1, b.2, fun A q d h r hn hq u => ((b.1 2).2 A q d h r u).trans ?_⟩
  have k : oneBeacon.checks ≤ 2 ^ 21 := by decide
  have hn : (n : ℝ) ≤ 2 ^ 36 := by exact_mod_cast hn
  have hq : (q : ℝ) + h ≤ 2 ^ 64 := by exact_mod_cast hq
  have k : (oneBeacon.checks : ℝ) ≤ 2 ^ 21 := by exact_mod_cast k
  have N : (q : ℝ) + h + (n * 2 ^ 28 : ℕ) + (0 : ℕ) * r + (2 : ℕ) * oneBeacon.checks ≤ 2 ^ 65 + 2 ^ 22 := by push_cast; linarith
  simp only [if_true]
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) N 3) (by norm_num)) (by positivity)) ?_
  norm_num
end Vrf.Hash.Signed
