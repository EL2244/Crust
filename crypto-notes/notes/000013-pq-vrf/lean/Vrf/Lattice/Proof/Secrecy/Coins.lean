import Vrf.Lattice.Proof.Secrecy.Plan
import Vrf.Math.Fresh
import Vrf.Math.Apart
import Vrf.Core.Proof.Lifts
import Vrf.Core.Proof.Tables
import Vrf.Qrom.Played
import Vrf.Qrom.Hide
/-! # Step 1 of Theorem 4: the streams that depend on the seed become private -/
noncomputable section
namespace Vrf.Lattice.Secrecy
namespace Coins
open Classical Common Core Quantum Streams Qrom Math

section General
variable {Q G α σ : Type} {R : Q → Type} {RG : G → Type}
theorem via_congr {C : Q → Prop} {p : Prog Q R α} (a : Avoids C p) {h h' : (x : Q) → Prog G RG (R x)}
    (e : ∀ x, ¬ C x → h x = h' x) : p.via h = p.via h' := by
  induction p with
  | ret => rfl
  | draw d k ih => exact congrArg _ (funext fun b => ih b (a b))
  | ask x k ih => rw [Prog.via, Prog.via, e x a.1]; exact congrArg _ (funext fun r => ih r (a.2 r))
theorem avoids_serve {C : G → Prop} {h : (x : Q) → σ → Prog G RG (R x × σ)} (a : ∀ x s, Avoids C (h x s)) (p : Prog Q R α) (s : σ) :
    Avoids C (p.serve h s) := by
  induction p generalizing s with
  | ret => trivial
  | draw d k ih => exact fun b => ih b s
  | ask x k ih => exact (a x s).bind fun r => ih r.1 r.2
/-- A host whose answers do not read its state. -/
theorem serve_blind {I : σ → Prop} {h : (x : Q) → σ → Prog G RG (R x × σ)} {g : (x : Q) → Prog G RG (R x)}
    (e : ∀ x s, I s → ∃ u : R x → σ, (∀ r, I (u r)) ∧ h x s = (fun r => (r, u r)) <$> g x) (p : Prog Q R α) (s : σ) (i : I s) :
    (p.serve h s >>= fun r => pure r.1) = p.via g := by
  induction p generalizing s with
  | ret => rfl
  | draw d k ih => exact congrArg _ (funext fun b => ih b s i)
  | ask x k ih =>
    obtain ⟨u, hu, e⟩ := e x s i
    rw [Prog.serve, Prog.via, e, ← bind_eq, ← bind_eq, LawfulMonad.bind_assoc, bind_map_left]
    exact congrArg _ (funext fun r => ih r _ (hu r))
theorem bare_one (S : Scheme Q R) (D) : (S.system (S.lasting 1 false true)).bare.run D () = S.keygen >>= fun y =>
    (D fun _ => y.1).serve (S.system (S.lasting 1 false true)).bare.host (fun _ => y.1, fun _ => (y.2, y.2)) >>= fun r => pure r.1 := by
  refine (Law.map_bind ..).trans ((Law.map_bind ..).trans ((Law.bind_assoc S.keygen _ _).trans (congrArg _ (funext fun y => ?_))))
  have e : Fin.cons (α := fun _ : Fin 1 => S.PK × S.SK) y Fin.elim0 = fun _ => y :=
    funext fun i : Fin 1 => by obtain rfl := Subsingleton.elim i 0; rfl
  exact congrArg (fun k : Fin 1 → S.PK × S.SK => (D fun i => (k i).1).serve (S.system (S.lasting 1 false true)).bare.host
    (fun i => (k i).1, fun i => ((k i).2, (k i).2)) >>= fun r => pure r.1) e
variable {P : Params}
theorem via_untilBody (h : (x : Q) → Prog G RG (R x)) {f : ℕ → Prog Q R (Verdict P)} (l : List ℕ) :
    (untilBody f l).via h = untilBody (fun a => (f a).via h) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [untilBody, via_bind, via_ite, via_pure, via_map, ih]
theorem avoids_untilBody {C : Q → Prop} {f : ℕ → Prog Q R (Verdict P)} (l : List ℕ) (h : ∀ a ∈ l, Avoids C (f a)) :
    Avoids C (untilBody f l) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    refine (h a (by simp)).bind fun v => ?_
    split_ifs
    exacts [trivial, (ih fun b hb => h b (by simp [hb])).map _]
theorem avoids_proveBy {C : Q → Prop} {H : Bytes → Prog Q R P.Stream} {att} {k : Key P} {x rnd} (h : Avoids C (H (hashIn P k.1.pk x 0 [])))
    (h' : ∀ b c, ∀ a < 4096, Avoids C (att (k.2, ⟨k.1.K, k.1.K7, k.1.pk, x, b, c⟩) rnd a)) : Avoids C (proveBy H att k x rnd) := by
  have m : ∀ a ∈ List.range 4096, a < 4096 := fun a => List.mem_range.1
  unfold proveBy
  generalize List.range 4096 = l at m
  refine h.bind fun σ => ?_
  dsimp only
  split
  exacts [trivial, (avoids_untilBody l fun a ha => h' _ _ a (m a ha)).bind fun _ => trivial]
end General

variable {P : Params}
/-! ## The points that name the seed -/
variable (P) in
def Valid : Cell → Prop | none => True | some c => c.1.length = P.offset 7 ∧ c.2.2.2 < 256 ^ 2
variable (P) in
def spot (w : Seed) : Cell → Bytes
  | none => xofIn P 1 (List.ofFn w)
  | some c => hashIn P c.1 c.2.1 3 (List.ofFn w ++ List.ofFn c.2.2.1 ++ toLE 2 c.2.2.2)
variable (P) in
def fore (w : Seed) (p : Bytes) : Bytes ⊕ Cell := if h : ∃ c, Valid P c ∧ spot P w c = p then .inr h.choose else .inl p
variable (P) in
def secret : Bytes ⊕ Cell → Bool | .inl p => kind P p = .seed || kind P p = .hash 3 | .inr _ => false
theorem spot_inj {w w' : Seed} {c c' : Cell} (h : Valid P c) (h' : Valid P c') (e : spot P w c = spot P w' c') : w = w' ∧ c = c' := by
  rcases c with _ | ⟨pk, x, r, a⟩ <;> rcases c' with _ | ⟨pk', x', r', a'⟩
  · exact ⟨List.ofFn_injective (xofIn_inj.1 e).2, rfl⟩
  · exact (xofIn_ne_hashIn (by decide) e).elim
  · exact (xofIn_ne_hashIn (by decide) e.symm).elim
  · obtain ⟨rfl, rfl, -, e⟩ := (hashIn_inj (h.1.trans h'.1.symm)).1 e
    obtain ⟨e, e'⟩ := List.append_inj e (by simp)
    obtain ⟨e₁, e₂⟩ := List.append_inj e (by simp)
    obtain rfl : r = r' := List.ofFn_injective e₂
    obtain rfl : a = a' := toLE_inj h.2 h'.2 e'
    exact ⟨List.ofFn_injective e₁, rfl⟩
theorem back_fore (w : Seed) (p : Bytes) : Sum.elim id (spot P w) (fore P w p) = p := by
  unfold fore; split_ifs with h
  exacts [h.choose_spec.2, rfl]
theorem fore_injective (w : Seed) : Function.Injective (fore P w) := Function.LeftInverse.injective (back_fore w)
theorem fore_spot (w : Seed) {c : Cell} (h : Valid P c) : fore P w (spot P w c) = .inr c := by
  have e : ∃ c', Valid P c' ∧ spot P w c' = spot P w c := ⟨c, h, rfl⟩
  rw [fore, dif_pos e, (spot_inj e.choose_spec.1 h e.choose_spec.2).2]
theorem moved {w : Seed} {p : Bytes} (h : fore P w p ≠ .inl p) : ∃ c, Valid P c ∧ spot P w c = p := by
  by_contra n; exact h (dif_neg n)
theorem secret_spot (w : Seed) {c : Cell} (h : Valid P c) : secret P (.inl (spot P w c)) := by
  rcases c with _ | c
  · simp [secret, spot]
  · simp [secret, spot, kind_hash h.1]

/-! ## The calls of the honest code -/
variable (P) in
def Invalid (z : Bytes ⊕ Cell) : Prop := ∃ c, z = .inr c ∧ ¬ Valid P c
theorem pk_length (k : Public P) : k.pk.length = P.offset 7 := keyBytes_length ..
variable (rule : Rule)
theorem first_avoids : Avoids (fun z => secret P z ∨ Invalid P z) ((cellCode P rule).first ()) := by
  refine Avoids.map _ ((Avoids.call (by simp [secret, Invalid, Valid])).bind fun s => ?_)
  simp only [left, keyFrom, shared, xof, via_bind, via_map, via_each, via_call, via_pure]
  refine Avoids.bind (Avoids.map _ (Avoids.each fun i => ⟨?_, fun _ => trivial⟩)) fun _ => ⟨?_, fun _ => trivial⟩ <;>
    simp only [secret, Invalid, kind_matrix, kind_bind] <;> simp
theorem host_avoids (c : Ask) (s) : Avoids (fun z => secret P z ∨ Invalid P z) ((cellCode P rule).host (.inr c) s) := by
  have H (x : Input) (t : Fin 256) (d) (ht : t ≠ 3) : Avoids (fun z => secret P z ∨ Invalid P z)
      (call (R := Celled P) (.inl (hashIn P s.1.1.pk x t d))) :=
    .call (by simp [secret, Invalid, kind_hash (pk_length _), ht])
  rcases c with e | (⟨_, x, rnd⟩ | _) | e
  · exact (H _ _ _ (by decide)).bind fun _ => (H _ _ _ (by decide)).bind fun _ => trivial
  · refine Avoids.map _ (avoids_proveBy (H _ _ _ (by decide)) fun b c a ha =>
      (Avoids.call ?_).bind fun _ => (H _ _ _ (by decide)).bind fun _ => Avoids.pure _)
    simp [secret, Invalid, Valid, pk_length]; omega
  · trivial
  · exact e.elim
variable (D : Player P Prop)
theorem run_avoids : Avoids (Invalid P) ((cellCode P rule).run D ()) :=
  ((first_avoids rule).mono fun _ => .inr).bind fun _ => (avoids_serve (fun
    | .inl _, _ => (Avoids.call (by simp [Invalid])).map _
    | .inr c, s => (host_avoids rule c s).mono fun _ => .inr) _ _).bind fun _ => trivial
instance replies (x : Bytes ⊕ Ask) : Nonempty (Reply P x) := by
  rcases x with p | e | (_ | _) | e
  exacts [inferInstanceAs (Nonempty P.Stream), ⟨none⟩, ⟨none, [], none, []⟩, ⟨none⟩, e.elim]
theorem counted {q d h N : ℕ} (f : Fair P D q d h N) : Counted all (secret P) 1 q d h ((cellCode P rule).run D ()) := by
  have := around _ _ _ _ _ _ _ _ D (cellCode P rule) _ _ all (secret P) 1 q d h 1 0 0 0 f.1
    (fun | .inl p, s, _ => ⟨call (R := Celled P) (.inl p), ⟨rfl, Bool.toNat_le _, fun _ => trivial⟩, rfl⟩)
    (fun _ => Law.spends_of_calls ((first_avoids rule).mono fun _ => .inl).calls le_rfl fun y _ _ => Proof.own_zero (fun
      | .inl _, _, h => (h rfl).elim
      | .inr c, s, _ => ((host_avoids rule c s).mono fun _ => .inl).calls) _ _) fun _ _ => trivial
  simpa using ((plays _ _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()

/-! ## The real game under a seed -/
variable (P) in
def up : (z : Bytes ⊕ Cell) → P.Stream → Celled P z | .inl _, v => v | .inr _, v => v
/-- Each call goes to the point e z. -/
def sent {Z : Type} (e : Bytes ⊕ Cell → Z) (z : Bytes ⊕ Cell) : Prog Z (fun _ => P.Stream) (Celled P z) := up P z <$> call (e z)
theorem sent_inl {Z : Type} (e : Bytes ⊕ Cell → Z) (p) : sent (P := P) e (.inl p) = call (R := fun _ => P.Stream) (e (.inl p)) := id_map _
theorem sent_inr {Z : Type} (e : Bytes ⊕ Cell → Z) (c) : sent (P := P) e (.inr c) = call (R := fun _ => P.Stream) (e (.inr c)) := id_map _
/-- The answers of the real host under the key k. -/
def answer (k : SecretKey P) : (c : Bytes ⊕ Ask) → Hashing P (Reply P c)
  | .inl p => call p
  | .inr (.output e) => some <$> evaluate P k e.2
  | .inr (.act (.prove _ x rnd)) => prove rule k x rnd
  | .inr (.act (.corrupt _)) => pure none
  | .inr (.peek e) => e.elim
theorem real_eq : (user P rule).bare.run D () =
    sample (unif Seed) >>= fun w => expandSeed P w >>= fun k => (D fun _ => k.pk).via (answer rule k) := by
  refine (bare_one (scheme P rule) D).trans ((LawfulMonad.bind_assoc (sample (unif Seed)) _ _).trans (bind_congr fun w =>
    (LawfulMonad.bind_assoc (expandSeed P w) _ _).trans (bind_congr fun k => ?_)))
  refine serve_blind (σ := (Fin 1 → Bytes) × (Fin 1 → SecretKey P × SecretKey P)) (h := (user P rule).bare.host)
    (I := (· = (fun _ => k.pk, fun _ => (k, k)))) ?_ (D fun _ => k.pk) _ rfl
  rintro (p | e | (⟨i, x, rnd⟩ | _) | e) _ rfl
  · exact ⟨_, fun _ => rfl, rfl⟩
  · exact ⟨_, fun _ => rfl, rfl⟩
  · refine ⟨_, fun _ => rfl, ?_⟩
    show _ <$> _ <$> _ <$> prove rule k x rnd = _ <$> prove rule k x rnd
    simp only [Functor.map_map]
    exact congrArg (· <$> _) (funext fun r => congrArg (r, _, ·) (Function.update_eq_self i fun _ => (k, k)))
  · exact ⟨_, fun _ => rfl, rfl⟩
  · exact e.elim
theorem cell_eq (w : Seed) : ((cellCode P rule).run D ()).via (sent (Sum.elim id (spot P w))) =
    expandSeed P w >>= fun k => (D fun _ => k.pk).via (answer rule k) := by
  have key (k : SecretKey P) (u : Public P) (hw : k.seed = w) (e : u = ⟨k.K, k.K7, k.repeats⟩) (pk : k.pk = u.pk) :
      (((D fun _ => u.pk).serve (cellCode P rule).host ((u, k.S), []) >>= fun r => pure r.1).via (sent (Sum.elim id (spot P w)))) =
      (D fun _ => k.pk).via (answer rule k) := by
    rw [via_bind, pk]
    refine (congrArg (· >>= _) (Common.via_serve (σ := Key P × Memo P) ..)).trans
      (serve_blind (I := fun s : Key P × Memo P => s.1 = (u, k.S)) ?_ _ _ rfl)
    rintro (p | e | (⟨i, x, rnd⟩ | _) | e) ⟨_, m⟩ rfl
    · exact ⟨_, fun _ => rfl, rfl⟩
    · refine ⟨fun _ => (_, m), fun _ => rfl, ?_⟩
      simp only [cellCode, honest, answer, evaluate, out, hash, via_bind, via_call, sent_inl, pk, _root_.map_bind,
        Functor.map_map, bind_pure_comp, via_map]
      rfl
    · refine ⟨fun a => (_, ((x, rnd), a) :: m), fun _ => rfl, ?_⟩
      refine (via_map _ (proveBy _ _ (u, k.S) x rnd) _).trans (congrArg _ ?_)
      simp only [proveBy, answer, prove, hash, via_bind, via_call, sent_inl, pk]
      generalize List.range 4096 = l
      refine bind_congr fun σ => ?_
      cases claimOf P (dot P (inputVec P σ) k.S.k) with
      | none => subst e; rfl
      | some c =>
        simp only [via_bind, via_pure, via_untilBody, via_call, tryOn, sent_inl, sent_inr]
        subst e hw
        congr 2
        funext a
        simp only [attempt, hash, pk]
        rfl
    · exact ⟨fun _ => (_, m), fun _ => rfl, rfl⟩
    · exact e.elim
  rw [Code.run, via_bind]
  simp only [cellCode, honest, expandSeed, keyFrom, left, xof, LawfulMonad.bind_assoc, pure_bind, via_bind, via_call,
    via_pure, via_via, sent_inl, sent_inr, _root_.map_bind, map_pure, Sum.elim_inl, Sum.elim_inr, id, via_self]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => Eq.trans ?_ (key _ _ rfl rfl rfl)
  rw [via_bind]; rfl

/-! ## Hiding -/
abbrev Flat (P : Params) : Bytes ⊕ Cell → Type := fun _ => P.Stream
def flat (P : Params) : Env (Bytes ⊕ Cell) (Flat P) := .random fun _ => unif P.Stream
def games (P : Params) (ω : PMF Seed) : Games (Celled P) (Flat P) := ⟨Seed × Unit, do pure (← sample ω, ← pure ()), fun b z u =>
  if b then (·, u) <$> sent (Sum.elim (fore P u.1) .inr) z else (fun r => (r.1, u.1, r.2)) <$> (·, u.2) <$> sent id z,
  fun u z => pure (∃ p, z = .inl p ∧ fore P u.1 p ≠ .inl p)⟩
theorem games_chance (ω : PMF Seed) (b : Bool) (p : Prog _ (Celled P) Prop) : (games P ω).chance (flat P) b p (fun a _ => pure a) =
    ((ω.bind fun w => (flat P).law (p.via (sent (if b then Sum.elim (fore P w) .inr else id)))) True).toReal := by
  rw [Games.chance, Env.Pr, ← Env.law_sample_seq]
  congr 3
  simp only [games, LawfulMonad.bind_assoc, pure_bind]
  refine bind_congr fun w => serve_blind (I := (· = (w, ()))) ?_ _ _ rfl
  rintro z _ rfl
  cases b
  · exact ⟨_, fun _ => rfl, Functor.map_map ..⟩
  · exact ⟨_, fun _ => rfl, rfl⟩
theorem games_ok (ω : PMF Seed) : (games P ω).Ok all (secret P) := by
  refine ⟨fun b z s _ => ?_, fun _ _ => trivial, fun g z s h => ?_⟩
  · cases b
    · exact ⟨sent id z, fun _ => trivial, Functor.map_map ..⟩
    · exact ⟨sent (Sum.elim (fore P s.1) .inr) z, fun _ => trivial, rfl⟩
  · have e : Sum.elim (fore P s.1) .inr z = z := by
      rcases z with p | c
      · by_contra n
        rcases h with h | h
        · obtain ⟨c, v, rfl⟩ := moved n
          exact h.2 (secret_spot _ v)
        · have : (∃ p', Sum.inl p = (.inl p' : Bytes ⊕ Cell) ∧ fore P s.1 p' ≠ .inl p') ∈ (PMF.pure False).support :=
            h ▸ (PMF.mem_support_pure_iff ..).2 rfl
          exact ((PMF.mem_support_pure_iff ..).1 this).mp ⟨p, rfl, n⟩
      · rfl
    show fixed g (_ <$> _ <$> call (Sum.elim (fore P s.1) .inr z)) = _
    rw [e]; rfl
theorem seed_mass (w : Seed) : unif Seed w = .ofReal (2⁻¹ ^ 256) := by
  have : Fintype.card Seed = 2 ^ 256 := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_256]
  rw [PMF.uniformOfFintype_apply, this, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.inv_pow,
    Nat.cast_pow, Nat.cast_ofNat, ENNReal.ofReal_ofNat]
theorem games_hidden {ω : PMF Seed} {ε : ℝ} (h0 : 0 ≤ ε) (c : ∀ w, ω w = .ofReal ε) : (games P ω).Hidden (flat P) all (secret P) ε := by
  refine unread _ _ _ _ _ _ (flat P) ω (pure ()) (fun z u => (·, u) <$> sent id z) _ _ _ _ ε h0
    (Proof.whole_tabled (Proof.whole_random _) _) fun g s z _ _ => ?_
  show mean ω (fun w => PMF.pure (∃ p, z = .inl p ∧ fore P w p ≠ .inl p) True) ≤ _
  by_cases h : ∃ w p, z = .inl p ∧ fore P w p ≠ .inl p
  · obtain ⟨w, p, rfl, h⟩ := h
    rw [Common.mean, tsum_eq_single w fun w' n => ?_, c]
    · exact mul_le_of_le_one_right' (PMF.coe_le_one ..)
    · refine mul_eq_zero_of_right _ ((PMF.pure_apply ..).trans (if_neg fun e => ?_))
      obtain ⟨_, ⟨⟩, h'⟩ := e.mp trivial
      obtain ⟨c, v, e⟩ := moved h; obtain ⟨c', v', e'⟩ := moved h'
      exact n (spot_inj v' v (e'.trans e.symm)).1
  · rw [Common.mean, ENNReal.tsum_eq_zero.2 fun w => mul_eq_zero_of_right _ ((PMF.pure_apply ..).trans (if_neg fun e => h ⟨w, e.mp trivial⟩))]
    exact zero_le
theorem real_law (w : Seed) : (flat P).law (((cellCode P rule).run D ()).via (sent (Sum.elim (fore P w) .inr))) =
    (rom P).law (expandSeed P w >>= fun k => (D fun _ => k.pk).via (answer rule k)) := by
  rw [← cell_eq, rom, ← Apart.rename (ν := fun _ => unif P.Stream) (fore_injective w) (fun _ v => v) fun _ => PMF.map_id _, via_via]
  refine congrArg _ (via_congr (run_avoids rule D) fun z v => ?_)
  rcases z with p | c
  · rw [sent_inl, sent_inl, via_call]; exact (id_map _).symm
  · rw [sent_inr, sent_inr, via_call, Sum.elim_inr, Sum.elim_inr, fore_spot w (by_contra fun n => v ⟨c, rfl, n⟩)]
    exact (id_map _).symm
theorem cell_law (p : Prog _ (Celled P) Prop) : (flat P).law (p.via (sent id)) = (rom P).law (aside (fun _ => unif P.Stream) p) := by
  rw [Proof.law_aside, rom, Proof.law_random_two]
  exact Apart.rename (ν := fun _ => unif P.Stream) Function.injective_id (up P) (by rintro (_ | _) <;> exact PMF.map_id _) p
theorem gap {ω : PMF Seed} {ε : ℝ} (h0 : 0 ≤ ε) (c : ∀ w, ω w = .ofReal ε) {q d h N : ℕ} (f : Fair P D q d h N) :
    |(rom P).Pr (sample ω >>= fun w => expandSeed P w >>= fun k => (D fun _ => k.pk).via (answer rule k)) - cellGame P rule D| ≤
      gain q d h ε := by
  have := (hide _ _ _ _ _ (games P ω) (flat P) _ (fun a _ => pure a) _ _ 1 q d h ε h0
    (Proof.whole_tabled (Proof.whole_random _) _) (games_ok ω) (games_hidden h0 c) (counted rule D f)).1.1
  rw [event_all, games_chance, games_chance, add_zero, add_comm, Nat.cast_one, one_mul] at this
  simp only [if_true, real_law, Bool.false_eq_true, if_false, PMF.bind_const, cell_law] at this
  rwa [cellGame, gain, Env.Pr, Env.Pr, Env.law_sample_seq]
end Coins
theorem coins : Coins := fun P _ rule D q d h N _ f => by
  have := Coins.gap rule D (by positivity) Coins.seed_mass f
  rwa [← Coins.real_eq] at this
end Vrf.Lattice.Secrecy
