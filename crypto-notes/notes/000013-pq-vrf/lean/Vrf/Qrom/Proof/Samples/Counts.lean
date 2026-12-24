import Vrf.Qrom.Statement.Samples
import Quantum.Proof.BaseLaw
import Quantum.Proof.UnrollLift
/-! # Samples: the counts of the simulator, and where its samples come from -/
noncomputable section
namespace Vrf.Qrom.Samples
open Classical Common Quantum Quantum.Unrolled Matrix Finset
variable {I G X Y α β : Type} {RG : G → Type} {S : Regs} {n m r : ℕ}

/-! ## Moves are involutions -/
section Moves
variable [Fintype X] {full : Place X n m → Bool} {x : X}
theorem ends_eq (c : Fin n) (hc : #{x' | x' ≠ x ∧ full (.inl (.inl x'))} = c.1) (hf : ∀ c, full (.inr c)) :
    ends full x = if full (.inl (.inl x)) ∧ ¬full (.inl (.inr c)) then some (.inl (.inl x), .inl (.inr c))
      else if full (.inl (.inr c)) ∧ ¬full (.inl (.inl x)) then some (.inl (.inr c), .inl (.inl x)) else none := by
  obtain ⟨c, h⟩ := c
  dsimp only at hc
  subst hc
  rw [ends, dif_pos ⟨h, hf⟩]
theorem ends_some {e} (h : ends full x = some e) : ∃ c : Fin n, #{x' | x' ≠ x ∧ full (.inl (.inl x'))} = c.1 ∧
    (∀ c, full (.inr c)) ∧ full e.1 ∧ ¬full e.2 ∧ (e = (.inl (.inl x), .inl (.inr c)) ∨ e = (.inl (.inr c), .inl (.inl x))) := by
  unfold ends at h
  split at h
  · rename_i w
    refine ⟨⟨_, w.1⟩, rfl, w.2, ?_⟩
    dsimp only at h
    split_ifs at h with u v
    · cases h; exact ⟨u.1, u.2, .inl rfl⟩
    · cases h; exact ⟨v.1, v.2, .inr rfl⟩
  · cases h
theorem full_trade (t : Fin (2 * n)) (i : Fin (m + 1)) : full ∘ trade t i full x = full := by
  unfold trade
  cases h : ends full x with
  | none => rfl
  | some e =>
    obtain ⟨c, -, hf, h1, -⟩ := ends_some h
    funext k
    refine Equiv.apply_swap_eq_self (v := full) ?_ k
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact h1.trans (hf _).symm
theorem ends_flip {e} (h : ends full x = some e) : ends (full ∘ flip full x) x = some e.swap := by
  obtain ⟨c, hc, hf, h1, h2, he⟩ := ends_some h
  have w : flip full x = Equiv.swap (.inl (.inl x)) (.inl (.inr c)) := by
    rw [flip, h]
    rcases he with rfl | rfl
    · rfl
    · exact Equiv.swap_comm _ _
  rw [w, ends_eq c]
  · rcases he with rfl | rfl <;> simp_all
  · rw [← hc]
    refine congrArg card (filter_congr fun y _ => and_congr_right fun hy => ?_)
    rw [Function.comp, Equiv.swap_apply_of_ne_of_ne (by simpa using hy) (by simp)]
  · intro k
    rw [Function.comp, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    exact hf k
theorem flip_flip : flip (full ∘ flip full x) x = flip full x := by
  cases h : ends full x with
  | none =>
    have w : flip full x = 1 := by rw [flip, h]; rfl
    rw [w]; exact w
  | some e =>
    conv_lhs => rw [flip, ends_flip h]
    rw [flip, h]
    exact Equiv.swap_comm _ _
theorem move_move (p : (Fin S.K → S.X) → Option X) {τ : (Place X n m → Bool) → X → Equiv.Perm (Place X n m)}
    (h1 : ∀ full x, τ (full ∘ τ full x) x = τ full x) (h2 : ∀ full x k, τ full x (τ full x k) = k) :
    Function.Involutive (move (r := r) p τ) := fun z => by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  simp only [move]
  cases p fun i => (z.1 i).1 with
  | none => rfl
  | some x =>
    funext k
    have e := h1 (fun c => (z.2.2.2 c).isSome) x
    simp only [Function.comp_def] at e
    simp only [Option.elim, Function.comp, e, h2]
theorem move_flip (p : (Fin S.K → S.X) → Option X) : Function.Involutive (move (n := n) (m := m) (r := r) p flip) :=
  move_move p (fun _ _ => flip_flip) fun full x k => by
    unfold flip
    cases ends full x with
    | none => rfl
    | some e => exact Equiv.swap_apply_self _ _ _
theorem move_trade (p : (Fin S.K → S.X) → Option X) (t : Fin (2 * n)) (i : Fin (m + 1)) :
    Function.Involutive (move (r := r) p (trade t i)) :=
  move_move p (fun _ _ => by rw [full_trade]) fun full x k => by
    unfold trade
    cases ends full x with
    | none => rfl
    | some e => exact Equiv.swap_apply_self _ _ _
theorem load_load (l : Finset (Fin S.K)) (f : S.X → Prog (G ⊕ X) (Both RG X Y) S.V) :
    Function.Involutive (load (n := n) (m := m) (r := r) l f) := fun _ =>
  Prod.ext (funext fun _ => Prod.ext rfl (Equiv.swap_apply_self _ _ _)) rfl
end Moves

/-! ## The test keeps the norm -/
theorem pull_square {π : S.Basis → S.Basis} (h : Function.Involutive π) : (pull π)ᴴ * pull π = 1 := by
  simpa using pull_keeps h.injective
theorem pull_star {π : S.Basis → S.Basis} (h : Function.Involutive π) : (pull π)ᴴ = pull π := by
  ext a b
  simp only [conjTranspose_apply, pull, of_apply]
  by_cases e : a = π b
  · simp [e, h b]
  · have : b ≠ π a := fun w => e (by rw [w, h a])
    simp [e, this]
theorem one_congr {ι : Type} (d d' : DecidableEq ι) : (@Matrix.one ι ℂ d _ _).one = (@Matrix.one ι ℂ d' _ _).one := by
  rw [Subsingleton.elim d d']
theorem test_keeps {ι : Type} [Fintype ι] [DecidableEq ι] (T : Fin (m + 1) → Matrix ι ι ℂ) (F : Matrix ι ι ℂ) (h1 : ∀ i, (T i)ᴴ = T i)
    (h2 : ∀ i, (T i)ᴴ * T i = 1) (h3 : Fᴴ * F = 1) :
    ∑ i, (((√(m + 1) : ℝ) : ℂ)⁻¹ • (1 + T i * (F - 1) * ((m + 1 : ℂ)⁻¹ • ∑ j, T j)))ᴴ *
      (((√(m + 1) : ℝ) : ℂ)⁻¹ • (1 + T i * (F - 1) * ((m + 1 : ℂ)⁻¹ • ∑ j, T j))) = 1 := by
  have hm : (m + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero m
  generalize hA : (m + 1 : ℂ)⁻¹ • ∑ j, T j = A
  have sA : Aᴴ = A := by
    rw [← hA, conjTranspose_smul, conjTranspose_sum]; simp [h1]
  have tA : ∑ j, T j = (m + 1 : ℂ) • A := by rw [← hA, smul_smul, mul_inv_cancel₀ hm, one_smul]
  have c : star ((√(m + 1) : ℝ) : ℂ)⁻¹ * ((√(m + 1) : ℝ) : ℂ)⁻¹ = (m + 1 : ℂ)⁻¹ := by
    rw [star_inv₀, RCLike.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    simp
  have e (i) : (1 + T i * (F - 1) * A)ᴴ * (1 + T i * (F - 1) * A) =
      (1 + A * (2 - F - Fᴴ) * A) + T i * ((F - 1) * A) + A * (Fᴴ - 1) * T i := by
    have : (1 + T i * (F - 1) * A)ᴴ * (1 + T i * (F - 1) * A) =
      1 + A * ((Fᴴ - 1) * ((T i)ᴴ * T i) * (F - 1)) * A + T i * ((F - 1) * A) + A * (Fᴴ - 1) * (T i)ᴴ := by
      simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, sA]
      noncomm_ring
    rw [this, h2, h1]
    have : (Fᴴ - 1) * 1 * (F - 1) = Fᴴ * F + 1 - F - Fᴴ := by noncomm_ring
    rw [this, h3, one_add_one_eq_two]
  simp only [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, e]
  rw [← smul_sum, mul_comm, c, sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, tA, sum_const, card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_add_one, smul_mul_assoc, mul_smul_comm, ← smul_add, ← smul_add,
    smul_smul, inv_mul_cancel₀ hm, one_smul]
  noncomm_ring

/-! ## Keeps -/
section Keeps
variable [Fintype X] {o : G → Bool} {ok : Prog G RG (regs S X n m r).V → Prop} {q d h : ℕ}
theorem caps_test (t : ℕ) (p : (Fin S.K → S.X) → Option X) {k : Tree (regs S X n m r) G RG α} (hk : k.Caps o ok q d h) :
    (test t p k).Caps o ok q d h := by
  unfold test
  split
  · rename_i ht
    exact ⟨(test_keeps (fun i => pull (move (r := r) p (trade ⟨t, ht⟩ i))) (pull (move p flip)) (fun i => pull_star (move_trade p _ i))
      (fun i => (pull_square (move_trade p _ i)).trans (one_congr _ _))
      ((pull_square (move_flip p)).trans (one_congr _ _))).trans (one_congr _ _), fun _ => hk⟩
  · exact hk
theorem caps_tests (L : List ((Fin S.K → S.X) → Option X)) (t : ℕ) {k : Tree (regs S X n m r) G RG α}
    (hk : k.Caps o ok q d h) : (tests L t k).Caps o ok q d h := by
  induction L generalizing t with
  | nil => exact hk
  | cons p L ih => exact caps_test t p (ih _)
omit [Fintype X] in
theorem plain_feed [Zero β] {a : G → Bool} (y : Option Y) {f : Prog (G ⊕ X) (Both RG X Y) β} {k : ℕ}
    (u : Law.Plain (Sum.elim a fun _ => false) f k) : Law.Plain a (feed y f) k := by
  induction f generalizing k with
  | ret b => trivial
  | draw p g ih => exact u.elim
  | ask x g ih =>
    rcases x with x | x
    · exact ⟨u.1, u.2.1, fun v => ih v (u.2.2 v)⟩
    · exact absurd u.1 (by simp)
omit [Fintype X] in
theorem lead_feed [Zero β] {a : G → Bool} (y : Option Y) {f : Prog (G ⊕ X) (Both RG X Y) β} {k : ℕ}
    (u : Lead a k f) : Law.Plain a (feed y f) k := by
  rcases f with b | ⟨p, g⟩ | ⟨x | x, g⟩
  · trivial
  · exact u.elim
  · exact plain_feed y u
  · cases y with
    | none => trivial
    | some v => exact plain_feed (f := g v) (some v) (u v)
variable [Fintype Y]
theorem outcome_bijective : Function.Bijective (outcome (Y := Y)) :=
  ((finSuccEquiv _).trans (Fintype.equivFin Y).symm.optionCongr).bijective
omit [Fintype X] in
theorem measure_keeps {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → Option Y) :
    ∑ o, (diagonal fun z => if v z = outcome o then (1 : ℂ) else 0)ᴴ * (diagonal fun z => if v z = outcome o then (1 : ℂ) else 0) = 1 := by
  simp only [diagonal_conjTranspose, diagonal_mul_diagonal]
  ext z z'
  by_cases hz : z = z'
  swap
  · simp [Matrix.sum_apply, hz]
  subst hz
  obtain ⟨o, e⟩ := outcome_bijective.2 (v z)
  rw [Matrix.sum_apply, sum_eq_single o]
  · simp [e]
  · intro o' _ w
    have : v z ≠ outcome o' := fun u => w (outcome_bijective.1 (u.symm.trans e.symm))
    simp [this]
  · simp
theorem caps_pool {a c : G → Bool} {k : ℕ} (s : Fin r → Y) (b : α) {T : Tree S (G ⊕ X) (Both RG X Y) α}
    (u : T.Caps (Sum.elim c fun _ => false) (Lead a k) q d h) (t : ℕ) :
    (pool (n := n) (m := m) s b T t).Caps c (Law.Plain a · k) q d h := by
  induction T generalizing q d h t with
  | ret a => trivial
  | draw p g ih => exact fun v hv => ih v (u v hv) t
  | ask x g ih =>
    rcases x with x | x
    · exact ⟨u.1, fun v => ih v (u.2 v) t⟩
    · refine caps_test _ _ ⟨(measure_keeps _).trans (one_congr _ _), fun i => ?_⟩
      dsimp only
      cases outcome i with
      | none => trivial
      | some y =>
        simp only [Option.elim]
        split
        · exact caps_test _ _ (ih y (u.2 y) _)
        · trivial
  | act j op g ih => exact ⟨widen_keeps _ u.1, fun i => ih i (u.2 i) t⟩
  | layer l f g ih =>
    exact caps_tests _ _ (caps_step (load_load l f).injective ⟨fun x => lead_feed _ (u.1 x.1), u.2.1, u.2.2.1,
      caps_step (load_load l f).injective (caps_tests _ _ (ih u.2.2.2 _))⟩)
omit [Fintype Y] in
theorem fresh_nonempty (hr : n + 2 * n * m ≤ r) : (fresh X n m r).Nonempty := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n ⊕ Fin (2 * n) × Fin m) (β := Fin r) (by simpa using hr)
  refine ⟨Sum.elim (Sum.elim (fun _ => none) fun c => some (e (.inl c))) fun c => some (e (.inr c)), ?_⟩
  simp only [fresh, mem_filter, mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro ((x | c) | c) <;> simp
  · rintro ((x | c) | c) ((x' | c') | c') <;> simp
theorem mass_start (B : Attacker I (G ⊕ X) (Both RG X Y) α) (b : α) (hr : n + 2 * n * m ≤ r) :
    mass (simulator B n m r b).start = mass B.start := by
  have hp : (0 : ℝ) < #(fresh X n m r) := Nat.cast_pos.2 (fresh_nonempty hr).card_pos
  unfold mass
  refine (sum_split split fun y c => ‖if (∀ i, c.1 i = none) ∧ c.2 ∈ fresh X n m r then
    B.start y / (√(#(fresh X n m r)) : ℝ) else 0‖ ^ 2).trans (sum_congr rfl fun y _ => ?_)
  rw [Fintype.sum_prod_type, sum_eq_single fun _ => none]
  · simp only [implies_true, true_and, apply_ite fun z : ℂ => ‖z‖ ^ 2]
    rw [norm_zero, zero_pow two_ne_zero, sum_ite_mem, univ_inter, sum_const, norm_div, div_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt hp.le, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne']
  · intro c _ hc
    have : ¬∀ i, c i = none := fun w => hc (funext w)
    simp [this]
  · simp
end Keeps
theorem keeps : Keeps := fun _ _ _ _ _ _ _ _ B _ _ _ _ _ _ _ u _ _ _ b hr =>
  ⟨(mass_start B b hr).trans u.1, fun i => caps_pool i.2 b (u.2 i.1) 0⟩

/-! ## Counted and Inside -/
theorem reads_of_caps {t : Tree S (G ⊕ X) (Both RG X Y) α} {c : G ⊕ X → Bool} {ok q d h} (hc : ∀ x, c (.inr x))
    (u : t.Caps c ok q d h) (l : q + h ≤ n) : Reads t n := by
  induction t generalizing q d h n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (u b hb) l
  | ask x k ih =>
    have e : x.isRight.toNat ≤ (c x).toNat := by rcases x with x | x <;> simp [hc]
    have := u.1
    exact ⟨by omega, fun y => ih y (u.2 y) (by omega)⟩
  | act j op k ih => exact fun i => ih i (u.2 i) l
  | layer s f k ih =>
    have e : #(readers s f) ≤ #s := by unfold readers; split <;> simp
    have := u.2.1
    exact ⟨by omega, ih u.2.2.2 (by omega)⟩
theorem counted : Counted := fun _ _ _ _ _ _ _ _ _ _ _ _ hc u => reads_of_caps hc u le_rfl
theorem lead_map {a : G → Bool} {k : ℕ} {γ : Type} {f : Prog (G ⊕ X) (Both RG X Y) β} (u : Lead a k f) (g : β → γ) :
    Lead a k (g <$> f) := by
  rcases f with b | ⟨p, f⟩ | ⟨x | x, f⟩
  · trivial
  · exact u.elim
  · exact (plain_map g).2 u
  · exact fun y => (plain_map g).2 (u y)
section Inside
variable {Q σ : Type} {R : Q → Type} {host : (x : Q) → σ → Prog (G ⊕ X) (Both RG X Y) (R x × σ)} {o : Q → Bool} {a : G → Bool} {k : ℕ}
  (hh : ∀ x s, o x → ∃ f, Lead a k f ∧ host x s = (·, s) <$> f)
include hh
theorem lead_serve {f : Prog Q R β} (u : Law.Plain o f 1) (s : σ) : Lead a k (Prod.fst <$> f.serve host s) := by
  rcases f with b | ⟨p, f⟩ | ⟨x, f⟩
  · trivial
  · exact u.elim
  · obtain ⟨g, hg, e⟩ := hh x s u.1
    have w (y) : ∃ v, f y = .ret v := by
      have := u.2.2 y
      generalize f y = f' at this
      rcases f' with b | ⟨p, f⟩ | ⟨x, f⟩
      · exact ⟨b, rfl⟩
      · exact this.elim
      · exact absurd this.2.1 (by simp)
    choose v hv using w
    have : Prod.fst <$> (Prog.ask x f).serve host s = v <$> g := by
      simp only [Prog.serve, hv, e, Law.map_eq, Law.bind_assoc]; rfl
    rw [this]; exact lead_map hg v
theorem caps_inside {last : α → σ → Prog (G ⊕ X) (Both RG X Y) β} {w : Q → Bool} {u : G ⊕ X → Bool} {j n₂ : ℕ}
    (h1 : ∀ x s, Law.Calls u (host x s) (j * (w x).toNat)) (h2 : ∀ y s, Law.Calls u (last y s) n₂) {t : Tree S Q R α} {q d h}
    (c : t.Caps w (Law.Plain o · 1) q d h) (l : j * h + n₂ ≤ n) (s : σ) : (t.serve host last s).Caps u (Lead a k) q d n := by
  induction t generalizing q d h n s with
  | ret y => exact caps_after.2 (Law.spends_of_calls (h2 y s) (by omega) fun _ _ _ => trivial)
  | draw p f ih => exact fun b hb => ih b (c b hb) l s
  | ask x f ih =>
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le c.1
    rw [mul_add] at l
    refine caps_after.2 (Law.spends_of_calls (h1 x s) (by omega) fun y _ _ => ih y.1 (c.2 y.1) ?_ y.2)
    rw [Nat.add_sub_cancel_left]; omega
  | act i op f ih => exact ⟨c.1, fun i => ih i (c.2 i) l s⟩
  | layer i f t ih => exact ⟨fun x => lead_serve hh (c.1 x) s, c.2.1, c.2.2.1, ih c.2.2.2 l s⟩
end Inside
theorem inside : Inside := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hh h0 h1 h2 =>
  ⟨hA.1, fun i => caps_after.2 (Law.spends_of_calls (h0 i) (by omega) fun y _ _ =>
    caps_inside hh h1 h2 (hA.2 y.1) (by omega) y.2)⟩

/-! ## FromPool -/
/-- Each call meets `M` and each result meets `P`. -/
def Safe (M : G → Prop) (P : β → Prop) : Prog G RG β → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Safe M P (k b)
  | .ask g k => M g ∧ ∀ u, Safe M P (k u)
section FromPool
variable {M : G → Prop} {P : α → Prop}
theorem Safe.leaves {p : Prog G RG α} (u : Safe M P p) : Leaves P p := by
  induction p with
  | ret a => exact u
  | draw p k ih => exact fun b => ih b (u b)
  | ask g k ih => exact fun b => ih b (u.2 b)
theorem Safe.calls {p : Prog G RG α} (u : Safe M P p) {c : G → Bool} (hc : ∀ g, M g → ¬c g) : Law.Calls c p 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b (u b)
  | ask g k ih =>
    have e : (c g).toNat = 0 := by simp [hc g u.1]
    exact ⟨e.le, fun b => by rw [e]; exact ih b (u.2 b)⟩
theorem Safe.bind {p : Prog G RG β} {f : β → Prog G RG α} (u : Safe M (fun _ => True) p) (v : ∀ b, Safe M P (f b)) :
    Safe M P (p.bind f) := by
  induction p with
  | ret a => exact v a
  | draw p k ih => exact fun b => ih b (u b)
  | ask g k ih => exact ⟨u.1, fun b => ih b (u.2 b)⟩
theorem safe_each {j : ℕ} {F : Fin j → Prog G RG β} (u : ∀ i, Safe M (fun _ => True) (F i)) :
    Safe M (fun _ => True) (each j F) := by
  induction j with
  | zero => trivial
  | succ j ih => exact (u 0).bind fun _ => (ih fun i => u i.succ).bind fun _ => trivial
theorem safe_every {f : S.X → Prog G RG S.V} (u : ∀ x, Safe M (fun _ => True) (f x)) : Safe M (fun _ => True) (every f) :=
  (safe_each fun _ => u _).bind fun _ => trivial
theorem safe_feed [Zero β] {T : Set Y} {y : Option Y} (hy : ∀ v ∈ y, v ∈ T) {f : Prog (G ⊕ X) (Both RG X Y) β}
    (u : Stays T M (fun _ => True) f) : Safe M (fun _ => True) (feed y f) := by
  induction f with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (u b)
  | ask x k ih =>
    rcases x with x | x
    · exact ⟨u.1, fun b => ih b (u.2 b)⟩
    · cases y with
      | none => trivial
      | some v => exact ih v (u v (hy v rfl))
variable [Fintype X]
theorem safe_test (t : ℕ) (p : (Fin S.K → S.X) → Option X) {k : Tree (regs S X n m r) G RG α}
    (hk : ∀ ψ, Safe M P (k.shadow ψ)) (ψ) : Safe M P ((test t p k).shadow ψ) := by
  unfold test
  split
  · exact fun _ => hk _
  · exact hk _
theorem safe_tests (L : List ((Fin S.K → S.X) → Option X)) (t : ℕ) {k : Tree (regs S X n m r) G RG α}
    (hk : ∀ ψ, Safe M P (k.shadow ψ)) (ψ) : Safe M P ((tests L t k).shadow ψ) := by
  induction L generalizing t ψ with
  | nil => exact hk ψ
  | cons p L ih => exact safe_test t p (ih _) ψ
theorem safe_pool [Fintype Y] (s : Fin r → Y) {b : α} (hb : P b) {T : Tree S (G ⊕ X) (Both RG X Y) α}
    (u : Stays (Set.range s) M P T.skel) (v : Routines (Set.range s) M T) (t : ℕ) (ψ) :
    Safe M P ((pool (n := n) (m := m) s b T t).shadow ψ) := by
  induction T generalizing t ψ with
  | ret a => exact u
  | draw p k ih => exact fun c => ih c (u c) (v c) t ψ
  | ask x k ih =>
    rcases x with x | x
    · exact ⟨u.1, fun c => ih c (u.2 c) (v c) t ψ⟩
    · refine safe_test _ _ (fun ψ i => ?_) ψ
      dsimp only
      cases outcome i with
      | none => exact hb
      | some y =>
        simp only [Option.elim]
        split
        · rename_i hy
          exact safe_test _ _ (ih y (u y hy) (v y hy) _) _
        · exact hb
  | act j op k ih => exact fun i => ih i (u i) (v i) t _
  | layer l f k ih =>
    refine safe_tests _ _ (fun ψ _ => ?_) ψ
    refine (safe_every (S := regs S X n m r) fun x => safe_feed (fun y hy => ?_) (v.1 x.1)).bind fun _ _ => safe_tests _ _ (ih u v.2 _) _
    obtain ⟨i, -, rfl⟩ := Option.mem_map.1 hy
    exact ⟨i, rfl⟩
end FromPool
theorem fromPool : FromPool := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ s _ _ u v hb =>
  ⟨(safe_pool s hb u v 0 _).leaves, fun _ hc => (safe_pool s hb u v 0 _).calls hc⟩
end Vrf.Qrom.Samples
