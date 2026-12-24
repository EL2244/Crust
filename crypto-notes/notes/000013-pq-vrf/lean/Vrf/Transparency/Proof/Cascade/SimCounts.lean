import Vrf.Transparency.Statement.CascadeSimulator
import Vrf.Transparency.Proof.Cascade.Counts
import Vrf.Core.Proof.Many
/-! # The calls of the cascade's simulator -/
noncomputable section
namespace Vrf.Transparency.Cascade
open Classical Vrf.Core Vrf.Core.Proof
open Common hiding right
variable {Q J α : Type} {R : Q → Type} {S : Scheme Q R} {N : ℕ} {asked : Bool} (tag : Fin N → S.PK → J) (μ : PMF S.In) (k : Fin N → S.PK)
  {o : (Q ⊕ (Keys S N asked).Ask) ⊕ Cell S J → Bool} {w : ℕ}

theorem calls_patched {set} {p : Prog _ (Below S N asked J) α} {n} (h : Law.Calls o p n) : Law.Calls o (patched asked set p) n := by
  refine one_mul n ▸ Hop.calls_via h ?_
  rintro (c | z)
  · exact Hop.calls_call _ (one_mul _).ge
  · dsimp only; cases set z
    exacts [Hop.calls_call _ (one_mul _).ge, trivial]
theorem leaves_patched {set} {p : Prog _ (Below S N asked J) α} {P} (h : Leaves P p) : Leaves P (patched asked set p) := by
  induction p with
  | ret a => exact h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact Hop.leaves_bind (Hop.leaves_true _) fun r _ => ih r (h r)
variable (st : ∀ a j u, Law.Calls o (step asked tag k a j u) w)
include st
theorem calls_learn (l : List (S.In × Fin N × S.In)) (set) : Law.Calls o (l.foldlM (learn asked tag k) set) (w * N * l.length) := by
  induction l generalizing set with
  | nil => trivial
  | cons r l ih =>
    rw [List.foldlM_cons]
    refine Hop.calls_le (Hop.calls_add (calls_patched (calls_chain tag k st _ _ _)) fun s =>
      Law.calls_map.2 (Hop.calls_call (n := w) _ (st none r.2.1 (last r.1 s)).1)) ih ?_
    have : w * (r.2.1 + 1) ≤ w * N := Nat.mul_le_mul_left w r.2.1.2
    rw [List.length_cons, mul_add _ _ 1, mul_one, add_comm (_ * _ * _)]; exact Nat.add_le_add_right this _
theorem calls_simulator {d : Calls S N J → Bool} (pass : ∀ c, o (.inl (.inl c)) = d (.pass c)) (hash : ∀ z, o (.inr z) = d (.hash z))
    (steal : ∀ j, o (.inl (.inr (.act (.corrupt j)))) = d (.steal j)) (p : Prog (Calls S N J) (Reply S N) α) (n m : ℕ) (t : Desk S.In N) (s)
    (hn : Law.Calls (fun | .insert _ | .lookup .. => true | _ => false) p n) (hm : Law.Calls d p m) :
    Law.Calls o ((p.serve leaks t).serve (simulator asked tag μ k) s)
      (m + (n * (2 * (w * N)) + w * N * t.secret.length + (N - 1 - t.gen) * (w * (s.1.length + n)))) := by
  have split (l : List (S.In × Fin N × S.In)) (P : _ → Prop) [DecidablePred P] :
      w * N * (l.filter (P ·)).length + w * N * (l.filter (¬ P ·)).length = w * N * l.length := by
    rw [← mul_add, List.length_eq_length_filter_add (l := l) (P ·)]; simp
  induction p generalizing n m t s with
  | ret a => trivial
  | draw l p ih => exact fun x h => ih x _ _ t s (hn x h) (hm x h)
  | ask c p ih =>
    have ih r t s := ih r _ _ t s (hn.2 r) (hm.2 r)
    have stay r := Law.calls_mono (ih r t s) (show _ ≤ m + (n * (2 * (w * N)) + w * N * t.secret.length + (N - 1 - t.gen) * (w * (s.1.length + n))) by
      gcongr <;> exact Nat.sub_le ..)
    have ch set a x := Law.calls_mono (calls_patched (set := set) (calls_chain tag k st a x (t.gen + 1))) (Nat.mul_le_mul_left w t.gen.2)
    have m1 := hm.1
    have n1 := hn.1
    change Law.Calls o ((leaks c t >>= _).serve _ s) _
    rcases c with c | z | x | ⟨x, a⟩ | a | j | ⟨x₀, x₁⟩ <;> simp only [leaks, Bool.toNat_false, Bool.toNat_true, Nat.sub_zero] at ih n1 ⊢
    all_goals try split_ifs with h h'
    all_goals first | exact stay _ | simp only [bind_map_left, serve_seq, serve_call, simulator, LawfulMonad.bind_assoc, Option.elim]
    · exact ⟨by rw [pass]; omega, fun r => Law.calls_mono (ih r t s) (by rw [pass]; omega)⟩
    · exact Hop.calls_le (calls_patched (Hop.calls_call _ (congrArg _ (hash z)).le)) (fun r => ih r t s) (by omega)
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' n1
      refine Hop.calls_le (ch ..) (fun l => by
        simpa only [List.length_append, List.length_singleton] using ih (some (last x l)) { t with named := x :: t.named } (s.1 ++ [last x l], s.2)) ?_
      simp only [Nat.add_sub_cancel, add_assoc, add_comm 1 n, add_mul, List.length_cons, List.length_nil, zero_add]; omega
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' n1
      refine fun y _ => Law.calls_mono (ih (some y) { t with named := x :: t.named, secret := (x, t.gen, y) :: t.secret } (s.1 ++ [y], s.2)) ?_
      simp only [Nat.add_sub_cancel, add_assoc, add_comm 1 n, add_mul, mul_add (w * N), List.length_append, List.length_cons, List.length_nil,
        zero_add]; omega
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' n1
      refine Hop.calls_le (calls_learn tag k st _ _) (fun set => Hop.calls_add (ch ..) fun _ => by simpa only using ih _ _ (s.1, set)) ?_
      have := split t.secret (·.1 = x)
      have : (N - 1 - t.gen) * (w * (s.1.length + n)) ≤ (N - 1 - t.gen) * (w * (s.1.length + (n + 1))) := by gcongr; omega
      simp only [Nat.add_sub_cancel, add_mul, ne_eq] at *; omega
    · obtain ⟨c, l⟩ := calls_all tag k st (some a) ⟨_, h⟩ s.1
      refine calls_then (calls_patched c) (leaves_patched l) (fun r e => by
        simpa only [List.length_map, e] using ih (some r) { t with gen := ⟨_, h⟩, looked := [] } (r.map (·.1), s.2)) ?_
      obtain ⟨e, he⟩ : ∃ e, N - 1 - t.gen = e + 1 ∧ N - 1 - (t.gen + 1) = e := ⟨_, by omega, rfl⟩
      simp only [he.1, he.2, add_mul, mul_add, one_mul]; omega
    · refine Hop.calls_le (calls_learn tag k st _ _) (fun set => Hop.calls_add (Hop.calls_call _ (congrArg _ (steal j)).le) fun _ => by
        simpa only using ih _ _ (s.1, set)) ?_
      have := split t.secret (·.2.1 = j)
      simp only [ne_eq] at *; omega
omit st
theorem calls_whole [NeZero N] {p : Prog (Calls S N J) (Reply S N) α} {n m : ℕ}
    (hn : Law.Calls (fun | .insert _ | .lookup .. => true | _ => false) p n) (o : Q ⊕ (Keys S N asked).Ask → Bool) (w) {d}
    (out : ∀ e, (o (.inr (.output e))).toNat ≤ w) (prove : ∀ i x a, (o (.inr (.act (.prove i x a)))).toNat ≤ w) (pass : ∀ c, o (.inl c) = d (.pass c))
    (hash : ∀ z, false = d (.hash z)) (steal : ∀ j, o (.inr (.act (.corrupt j))) = d (.steal j)) (hm : Law.Calls d p m) :
    Law.Calls (Sum.elim o fun _ => false) ((p.serve leaks ⟨0, [], [], [], []⟩).serve (simulator asked tag μ k) ([], fun _ => none))
      (m + 6 * n * N * w) := by
  refine Law.calls_mono (calls_simulator tag μ k (w := w + w) (fun a j u => ?_) pass hash steal _ n m _ _ hn hm) ?_
  · refine Hop.calls_add (Hop.calls_call _ (out _)) fun v => ⟨Nat.zero_le _, fun _ => ?_⟩
    rcases a with _ | a
    exacts [trivial, ⟨prove .., fun _ => trivial⟩]
  · have : (N - 1 - (0 : Fin N)) * ((w + w) * n) ≤ N * ((w + w) * n) := by gcongr; omega
    simp only [List.length_nil, mul_zero, add_zero, zero_add]
    rw [show 6 * n * N * w = n * (2 * ((w + w) * N)) + N * ((w + w) * n) by ring]; omega
theorem simulatorCounts_proof : SimulatorCounts := by
  intro Q J α R S N _ asked tag μ A k n m hn
  have go (o : Q ⊕ (Keys S N asked).Ask → Bool) {c} (h : Law.Calls (Sum.elim o fun _ => false) (((A k).serve leaks ⟨0, [], [], [], []⟩).serve
      (simulator asked tag μ k) ([], fun _ => none)) c) : Law.Calls o (simulated asked tag μ A k) c := by
    refine calls_aside (Law.calls_map.2 ?_)
    rw [serve_map]; exact Law.calls_map.2 h
  exact ⟨fun hm => go _ (calls_whole tag μ k hn _ 0 (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hm),
    fun hm => go _ (mul_one (6 * n * N) ▸ calls_whole tag μ k hn _ 1 (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hm)⟩

/-! ## The predictor -/
theorem calls_two {C D σ : Type} {A : C → Type} {B : D → Type} {o₁ o₂ : C → Bool} {o : D → Bool} {h : (c : C) → σ → Prog D B (A c × σ)}
    (hh : ∀ c s, Law.Calls o (h c s) ((o₁ c).toNat + (o₂ c).toNat * w)) {p : Prog C A α} {a b} (h₁ : Law.Calls o₁ p a) (h₂ : Law.Calls o₂ p b) (s) :
    Law.Calls o (p.serve h s) (a + b * w) := by
  induction p generalizing a b s with
  | ret _ => trivial
  | draw d f ih => exact fun x m => ih x (h₁ x m) (h₂ x m) s
  | ask c f ih =>
    refine Hop.calls_le (p := h c s) (hh c s) (fun r => ih r.1 (h₁.2 _) (h₂.2 _) r.2) ?_
    have := h₁.1; have := Nat.mul_le_mul_right w h₂.1
    rw [Nat.sub_mul]; omega
theorem calls_telling {p : Prog _ (Heard S N (J := J)) α} {s n} (h : Law.Calls o (p.serve (simulator asked tag μ k) s) n) :
    Law.Calls (Sum.elim o fun _ => false) (p.serve (telling asked tag μ k) s) n := by
  have seq {β γ : Type} (q : Prog _ (Below S N asked J) β) (f : β → Prog _ (Below S N asked J) γ) (f' : β → Prog _ (Two _ fun _ : Cell S J => Unit) γ) (n)
      (i : ∀ b n, Law.Calls o (f b) n → Law.Calls (Sum.elim o fun _ => false) (f' b) n) (h : Law.Calls o (q >>= f) n) :
      Law.Calls (Sum.elim o fun _ => false) (left q >>= f') n := by
    induction q generalizing n with
    | ret b => exact i b n h
    | draw d q ih => exact fun x m => ih x n (h x m)
    | ask c q ih => exact ⟨h.1, fun r => ih r _ (h.2 r)⟩
  induction p generalizing s n with
  | ret _ => trivial
  | draw d f ih => exact fun x m => ih x (h x m)
  | ask c f ih =>
    have := seq (simulator asked tag μ k c s) _ _ n (fun r _ => ih r.1) h
    cases c
    case hash z => exact ⟨Nat.zero_le _, fun _ => this⟩
    all_goals exact this
/-- The cost of a request that goes to the honest key or is answered here. -/
theorem calls_relay {o : Q ⊕ (One S asked).guessing.Ask → Bool} (t c s) (h : (o (.inr (System.plainAsk _ (Scheme.toAlone (users S N asked) c)))).toNat ≤ w)
    (h' : ∀ s, Law.Calls (o ∘ .inl) ((Keys S N asked).host (.inr c) s) w) :
    Law.Calls (Sum.elim o fun _ => false) (relay (J := J) asked t (.inl (.inl (.inr c))) s) w := by
  refine calls_left.2 (one_mul w ▸ Hop.calls_via (Many.stands_calls (U := users S N asked) t (m := o ∘ Sum.map id (System.plainAsk _)) c s h h') ?_)
  rintro (x | e | a | p) <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩
theorem foretellerCounts_proof : ForetellerCounts := by
  intro Q J R S N _ asked tag μ A t pk n m c w B
  have go (o : Q ⊕ (One S asked).guessing.Ask → Bool) (o₁ o₂) {a b e} (w) (he : Law.Calls (o ∘ .inl) (Scheme.seat (users S N asked) t pk) e)
      (hh : ∀ c s, Law.Calls (Sum.elim o fun _ => false) (relay asked t c s) ((o₁ c).toNat + (o₂ c).toNat * w))
      (h₁ : ∀ k, Law.Calls o₁ (((A k).serve leaks ⟨0, [], [], [], []⟩).serve (telling asked tag μ k) ([], fun _ => none)) a)
      (h₂ : ∀ k, Law.Calls o₂ (((A k).serve leaks ⟨0, [], [], [], []⟩).serve (telling asked tag μ k) ([], fun _ => none)) b) :
      Law.Calls o B (e + (a + b * w)) :=
    Hop.calls_add (calls_left.2 he) fun y => calls_aside (Law.calls_map.2 (calls_two hh (h₁ _) (h₂ _) _))
  have lone (o : Q ⊕ (One S asked).guessing.Ask → Bool) (off : ∀ x, o (.inl x) = false)
      (o₁ : ((Q ⊕ (Keys S N asked).Ask) ⊕ Cell S J) ⊕ Cell S J → Bool) {a}
      (ask : ∀ c, o (.inr (System.plainAsk _ (Scheme.toAlone (users S N asked) c))) = o₁ (.inl (.inl (.inr c))))
      (guess : ∀ z g, o (.inr (.act (.inr g))) = o₁ (.inr z))
      (h : ∀ k, Law.Calls o₁ (((A k).serve leaks ⟨0, [], [], [], []⟩).serve (telling asked tag μ k) ([], fun _ => none)) a) : Law.Calls o B a := by
    refine Law.calls_mono (go o o₁ (fun _ => false) (a := a) (b := 0) (e := 0) 0 (Many.calls_off off _ _) ?_ h fun _ => Many.calls_off (fun _ => rfl) _ _) (by omega)
    rintro (((x | c) | z) | ⟨j, x, _ | v⟩) s
    · exact ⟨(congrArg Bool.toNat (off x)).trans_le (Nat.zero_le _), fun _ => trivial⟩
    · exact calls_relay t c s (congrArg _ (ask c)).le fun _ => Many.calls_off off _ _
    · exact ⟨Nat.zero_le _, fun _ => trivial⟩
    · trivial
    · exact ⟨(congrArg _ (guess ..)).le, fun _ => trivial⟩
  let req : Q ⊕ (Keys S N asked).Ask → Bool := fun | .inr (.output _) | .inr (.act (.prove ..)) => true | _ => false
  have reqs (hn : ∀ k, Law.Calls (fun | .insert _ | .lookup .. => true | _ => false) (A k) n) (k) := calls_telling tag μ k
    (calls_whole (asked := asked) tag μ k (hn k) req 1 (fun _ => le_rfl) (fun _ _ _ => le_rfl) (d := fun _ => false) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (Many.calls_off (fun _ => rfl) _ 0))
  simp only [zero_add, mul_one] at reqs
  refine ⟨fun hm => lone _ (fun _ => rfl) Sum.isRight ?_ (fun _ _ => rfl) fun k => ?_, fun hn => ⟨fun hm => lone _ (fun _ => rfl) _ ?_ (fun _ _ => rfl)
    fun k => calls_telling tag μ k (calls_whole (asked := asked) tag μ k (hn k) (· matches .inr (.act (.corrupt _))) 0 (fun _ => le_rfl) (fun _ _ _ => le_rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (hm k)), lone _ (fun _ => rfl) _ ?_ (fun _ _ => rfl) (reqs hn), fun hc hm => Law.calls_mono
    (go _ _ _ w (Many.seat_calls (U := users S N asked) t hc pk) ?_ (fun k => calls_telling tag μ k (calls_whole tag μ k (hn k) Sum.isLeft 0
      (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (hm k))) (reqs hn)) (by simp only [mul_zero]; omega)⟩⟩
  · rintro (e | (_ | _) | p); exacts [rfl, rfl, rfl, p.elim]
  · refine Core.Proof.calls_serve (m := fun c : Leak Q (Cell S J) S.In S.Aux N => c matches .hash _) (fun c s => ?_)
      (Core.Proof.calls_serve (fun c t => ?_) (hm k) _) _
    · cases c
      case hash z => exact ⟨le_rfl, fun _ => calls_left.2 (Many.calls_off (fun _ => rfl) _ _)⟩
      all_goals exact calls_left.2 (Many.calls_off (fun _ => rfl) _ _)
    · cases c <;> simp only [leaks]
      all_goals try split_ifs
      all_goals first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
  · rintro (e | (_ | _) | p); exacts [rfl, rfl, rfl, p.elim]
  · rintro (e | (_ | _) | p); exacts [rfl, rfl, rfl, p.elim]
  · rintro (((x | e | (⟨i, x, a⟩ | i) | p) | z) | ⟨j, x, _ | v⟩) s
    · exact ⟨le_self_add, fun _ => trivial⟩
    · exact calls_relay t _ s (Nat.zero_le _) fun s => Law.calls_mono (Many.host_calls hc _ s) (by simp [req])
    · exact calls_relay t _ s (Nat.zero_le _) fun s => Law.calls_mono (Many.host_calls hc _ s) (by simp [req])
    · exact calls_relay t _ s (Nat.zero_le _) fun _ => trivial
    · exact p.elim
    · exact ⟨Nat.zero_le _, fun _ => trivial⟩
    · trivial
    · exact ⟨Nat.zero_le _, fun _ => trivial⟩
end Vrf.Transparency.Cascade
