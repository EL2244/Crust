import Vrf.Core.Witness.Superposed
import Vrf.Core.Statement.Groups
/-! # Tools for the tag and the committee: related hosts, and reductions to many users -/
noncomputable section
namespace Vrf.Core.Table
open Classical Common Function Pins Common.Hop Quantum Vrf.Core.Proof
open scoped ENNReal
section
variable {Z Q α β σ τ : Type} {V : Z → Type} {R : Q → Type} {g : (z : Z) → V z}
theorem Holds.eachAt {n : ℕ} {P : Fin n → α → Prop} {f : Fin n → Prog Z V α} (h : ∀ i, Holds g (P i) (f i)) :
    Holds g (fun v => ∀ i, P i (v i)) (Common.each n f) := by
  induction n with
  | zero => exact .pure fun i => i.elim0
  | succ n ih => exact (h 0).bind fun a u => (ih (P := fun i => P i.succ) fun i => h i.succ).bind fun v w => .pure (Fin.cases u w)
theorem Holds.mono {P P' : α → Prop} {p : Prog Z V α} (h : Holds g P p) (e : ∀ a, P a → P' a) : Holds g P' p := fun a u => e a (h a u)
theorem fixed_then (p : Prog Z V α) (k : α → Prog Z V Prop) : fixed g (p >>= k) True = mean (fixed g p) fun y => fixed g (k y) True := by
  rw [Hop.fixed_bind]; exact PMF.bind_apply ..
theorem le_of_holds {W : Prop} {p p' : Prog Z V Prop} (h : Holds g (· → W) p) (h' : W → Holds g id p') :
    fixed g p True ≤ fixed g p' True := by
  by_cases w : W
  · refine (PMF.coe_le_one _ _).trans ?_
    rw [← mean_ind_true]; exact le_mean _ fun a u => (ind_pos (h' w a u)).ge
  · rw [(h.mono fun a u v => w (u v)).zero]; exact zero_le
theorem Holds.anyOf_imp {l : List α} {f : α → Prog Z V Prop} {P : α → Prop} (h : ∀ a, Holds g (· → P a) (f a)) :
    Holds g (· → ∃ a ∈ l, P a) (Core.anyOf l f) := by
  induction l with
  | nil => exact .pure False.elim
  | cons a l ih =>
    exact (h a).bind fun u hu => ih.bind fun w hw => .pure fun e =>
      e.elim (fun e => ⟨a, .head _, hu e⟩) fun e => let ⟨b, m, v⟩ := hw e; ⟨b, .tail _ m, v⟩
theorem Holds.anyOf_of {l : List α} {f : α → Prog Z V Prop} {a} (m : a ∈ l) (h : Holds g id (f a)) : Holds g id (Core.anyOf l f) := by
  induction l with
  | nil => cases m
  | cons b l ih =>
    rcases List.mem_cons.1 m with rfl | m
    · exact h.bind fun u hu => (Holds.any _).bind fun w _ => .pure (.inl hu)
    · exact (Holds.any _).bind fun u _ => (ih m).bind fun w hw => .pure (.inr hw)
/-- Two hosts that give one answer and keep a relation. -/
theorem le_serve {Rel : σ → τ → Prop} {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)}
    (step : ∀ x s t, Rel s t → ∃ r s', Holds g (· = (r, s')) (h x s) ∧ Holds g (fun y => y.1 = r ∧ Rel s' y.2) (h' x t))
    {k : α × σ → Prog Z V Prop} {k' : α × τ → Prog Z V Prop}
    (last : ∀ a s t, Rel s t → fixed g (k (a, s)) True ≤ fixed g (k' (a, t)) True) (p : Prog Q R α) {s t} (u : Rel s t) :
    fixed g (p.serve h s >>= k) True ≤ fixed g (p.serve h' t >>= k') True := by
  induction p using Prog.induction_do generalizing s t with
  | hp a => exact last a s t u
  | hs β l f ih =>
    simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
    rw [fixed_then, fixed_then]; exact mean_mono _ fun b _ => ih b u
  | hc x f ih =>
    simp only [serve_seq, serve_call, LawfulMonad.bind_assoc]
    obtain ⟨r, s', e, e'⟩ := step x s t u
    rw [fixed_then, fixed_then]
    refine le_mean _ fun y hy => mean_le _ fun z hz => ?_
    obtain rfl := e z hz
    obtain ⟨rfl, v⟩ := e' y hy
    exact ih _ v
theorem calls_serve_mul {a : Z → Bool} {w : ℕ} {host : (x : Q) → σ → Prog Z V (R x × σ)} (hh : ∀ x s, Law.Calls a (host x s) w)
    {p : Prog Q R α} {q : ℕ} (hp : Law.Calls (fun _ => true) p q) (s : σ) : Law.Calls a (p.serve host s) (w * q) := by
  induction p generalizing q s with
  | ret b => trivial
  | draw l k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih =>
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by have : 1 ≤ q := hp.1; omega⟩
    exact Hop.calls_le (p := host x s) (hh x s) (fun r => ih r.1 (hp.2 r.1) r.2) (by simp [mul_add, add_comm])
end
variable {n N : ℕ} {K C Y : Type} [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y]
theorem costs : (vrf N K C Y).Costs N 1 := by
  refine ⟨?_, fun _ _ _ => ⟨⟨le_rfl, fun _ => trivial⟩, fun _ => trivial⟩⟩
  rw [keygen_eq]
  exact fun s _ => Many.calls_fmap _ (calls_mono (Hop.calls_each (n := 1) fun x => ⟨le_rfl, fun _ => trivial⟩) (mul_one _).le)
/-- A reduction to many users, followed by the reduction to one. -/
theorem many_via {I G α : Type} {RG : G → Type} {m w l q d h M : ℕ}
    (c : Code I (Two (Answer N K C Y) RG) α (Fin n → Fin N → C) (Two (Answer N K C Y) (users n N K C Y).Reply) (List ((Fin n × Fin N) × Y)))
    (pw : ∀ x s, c.host (.inl x) s = (·, s) <$> call (R := Two (Answer N K C Y) (users n N K C Y).Reply) (.inl x))
    (hf : ∀ k, Law.Calls (fun _ => true) (c.first k) 0) (hw : ∀ x s, Law.Calls (fun _ => true) (c.host (.inr x) s) w)
    (hl : ∀ r s, Law.Calls (fun _ => true) (c.last r s) l) (A : Attacker _ _ _ _) (hA : A.Caps Sum.isLeft 1 q d h)
    (hM : Sends Sum.isLeft A.shadow M) :
    (users n N K C Y).chance (rom N K C Y) ((users n N K C Y).predicts m) (c.run A.shadow) ≤ guessBound n K Y m q d (n * N + w * M + l + h) := by
  let U := (vrf N K C Y).lasting n true
  refine (((manyUsers _ _ _ U).1 _ (Lifting.tabled_random _ _)).1 m _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_).trans
    (le_of_eq (by rw [guessBound, Finset.card_fin, nsmul_eq_mul])))
  let e := Scheme.embeds U j (Scheme.guessesOf U j m)
  let b : Code I (Two (Answer N K C Y) RG) α (Fin 1 → Fin N → C) (Two (Answer N K C Y) (user N K C Y).Reply) (List ((Fin 1 × Fin N) × Y)) :=
    ⟨c.σ × e.σ, fun k => e.first k >>= fun y => (fun z => (z.1.1, z.1.2, z.2)) <$> (c.first y.1).serve e.host y.2, nest c.host e.host,
      fun a s => (c.last a s.1).serve e.host s.2 >>= fun w => e.last w.1 w.2⟩
  have run : e.run (c.run A.shadow) = b.run A.shadow := funext fun k => by
    rw [run_run]; simp only [b, Code.run, LawfulMonad.bind_assoc, bind_map_left]; rfl
  have one (x s) : Law.Calls Sum.isLeft (e.host x s) ((fun _ => true) x).toNat := by
    rcases x with x | x
    exacts [calls_map_call (R := Two (Answer N K C Y) (user N K C Y).Reply) (.inl x) (·, s) le_rfl,
      Many.stands_calls j x s (Nat.zero_le _) (Many.host_calls costs x)]
  have L : Lifted b Sum.isLeft Sum.isLeft (n * N + w * M + l) A := lifted_of_calls (fun x s u => ?_)
    (fun k => Hop.calls_add (m := 0) (Proof.calls_left.2 (Many.seat_calls j costs k)) fun y => Many.calls_fmap _ (calls_serve one (hf _) _))
    (fun x s u => ?_) (fun r s => Hop.calls_add (m := 0) (f := fun w : _ × e.σ => e.last w.1 w.2) (calls_serve one (hl _ _) _) fun _ => trivial) hM
  · obtain ⟨u, same⟩ := ((plays _ _ _ _ _ _ _ _ _).2.2.1 _ _ _ A q d h L hA).2 []
    have P := (plays _ Unit _ _ _ Prop _ (Answer N K C Y) Sum.isLeft).2.2.2.2 _ _ same
    have := (superposed (N := N) (K := K) (C := C) (Y := Y) q d _).2.2.1 m _ u
    rw [System.chance, ← Prog.Same.pr (P.1 _ ()), ← run] at this
    exact this
  · rcases x with x | x
    · exact ⟨call (R := Two (Answer N K C Y) (user N K C Y).Reply) (.inl x), plain_call rfl le_rfl, by
        show nest c.host e.host (.inl x) s = _
        rw [nest, pw]; rfl⟩
    · cases u
  · rcases x with x | x
    · exact absurd rfl u
    · exact Many.calls_fmap _ (calls_serve one (hw x _) _)
theorem many : Many n N K C Y := fun m q d h M A hA hM => by
  have := many_via (m := m) (w := 1) (l := 0) (thenDo pure) (fun _ _ => rfl) (fun _ => trivial)
    (fun x s => calls_map_call _ _ le_rfl) (fun _ _ => trivial) A hA hM
  rwa [show (thenDo pure).run A.shadow = A.shadow from funext fun k => (thenDo_run ..).trans (bind_pure _), one_mul, add_zero] at this
omit [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y] in
/-- An entry of a user is fresh if the log holds no proof, corruption or output for it. -/
theorem fresh_users {l : (users n N K C Y).Log} {j x} : System.Fresh l (j, x) ↔ ((.corrupt j, true) ∉ System.acts l ∧
    (.prove j x (), true) ∉ System.acts l) ∧ ∀ r, ⟨.output (j, x), r⟩ ∉ l := by
  refine and_congr_left fun _ => ⟨fun o => ⟨fun m => ?_, fun m => o ⟨_, List.suffix_rfl, .inr ⟨x, (), m, .inl rfl⟩⟩⟩, ?_⟩
  · obtain ⟨a, b, e⟩ := List.append_of_mem m
    exact o ⟨_, List.suffix_rfl, .inl ⟨b, e ▸ List.suffix_append _ _, trivial⟩⟩
  · rintro o ⟨l', s, ⟨l'', s', -⟩ | ⟨y, a, m, rfl | f⟩⟩
    exacts [o.1 ((s'.trans s).subset (.head _)), o.2 (s.subset m), f]
omit [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y] in
theorem fresh_after {l : (users n N K C Y).Log} {j x a r} (f : System.Fresh l (j, x)) (c : .corrupt j ≠ a) (p : .prove j x () ≠ a) :
    System.Fresh (⟨.act a, r⟩ :: l) (j, x) :=
  have u := fresh_users.1 f
  fresh_users.2 ⟨⟨fun m => (List.mem_cons.1 m).elim (fun e => c (Prod.mk.inj e).1) u.1.1,
    fun m => (List.mem_cons.1 m).elim (fun e => p (Prod.mk.inj e).1) u.1.2⟩, by simpa using u.2⟩
theorem le_tables {p p' : Prog (Point N K C) (Answer N K C Y) Prop} (H : ∀ h h', fixed (join h h') p True ≤ fixed (join h h') p' True) :
    (rom N K C Y).Pr p ≤ (rom N K C Y).Pr p' :=
  ENNReal.toReal_mono (PMF.apply_ne_top _ _) (by rw [rom_whole, rom_whole]; exact mean_mono _ fun h _ => mean_mono _ fun h' _ => H h h')
set_option exponentiation.threshold 800 in
theorem groupSizes : GroupSizes := by
  refine ⟨?_, ?_⟩
  · have a : √(work ((2 ^ 64 : ℕ) : ℝ) ((2 ^ 64 : ℕ) : ℝ) ((2 ^ 10 * 2 ^ 20 + 2 ^ 10 * 2 ^ 40 + 2 ^ 40 * 2 ^ 10 + 2 ^ 64 : ℕ) : ℝ) /
        Fintype.card (Fin (2 ^ 256))) ≤ 1 / 2 ^ 62 := by
      rw [work, Real.sqrt_mul_self (by positivity)]
      have : √((2 ^ 10 * 2 ^ 20 + 2 ^ 10 * 2 ^ 40 + 2 ^ 40 * 2 ^ 10 + 2 ^ 64 : ℕ) : ℝ) ≤ 2 ^ 33 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (add_le_add_left this _) 2) (by positivity)).trans ?_
      rw [Fintype.card_fin]; norm_num
    refine (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left a (by positivity)) _) (by positivity)).trans ?_
    rw [Fintype.card_fin]; norm_num
  · refine ⟨?_, ?_⟩ <;> simp only [clash, Fintype.card_fin] <;> push_cast <;> norm_num
end Vrf.Core.Table
