import Vrf.Core.Witness.Groups
import Vrf.Core.Statement.RealGroups
/-! # Honest parties that show seeds of the table, under quantum queries -/
noncomputable section
namespace Vrf.Core.Table
open Classical Common Function Pins Common.Hop Vrf.Qrom
open Quantum (Attacker)
open scoped ENNReal
set_option linter.unusedSectionVars false
structure Face (N : ℕ) (K G : Type) (RG : G → Type) (σ : Type) where
  (shown : σ → Fin N → Prop) (reveals : G → σ → Fin N → Prop) (next : G → σ → σ) (ans : (a : G) → σ → (Fin N → Option K) → RG a)
  grows : ∀ a l y, reveals a l y ∨ shown l y → shown (next a l) y
variable {N : ℕ} {K C Y G σ α : Type} {RG : G → Type} [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y]
variable (F : Face N K G RG σ) (l₀ : σ) (c : Fin N → C) (T : Fin 1 × Fin N → Y) (g : (z : Point N K C) → Answer N K C Y z)
namespace Face
def world (b : Bool) (s : Fin N → K) : (x : Point N K C ⊕ G) → σ → Two (Answer N K C Y) RG x × σ
  | .inl z, l => (orc c T g b (F.shown l) s z, l)
  | .inr a, l => (F.ans a l (part (F.reveals a l) s), F.next a l)
def val (b : Bool) (s : Fin N → K) (p : Prog _ (Two (Answer N K C Y) RG) Prop) (l : σ) : ℝ≥0∞ :=
  mean (lawWith (fun x l => .pure (F.world c T g b s x l)) p l) fun r => ind r.1
def games : Games (Two (Answer N K C Y) RG) fun _ : Option (Fin N) => K := ⟨σ, pure l₀, fun
  | b, .inl z, l => (·, l) <$> if b ∨ F.shown l (spot z).1 then (fun k => orc c T g b (F.shown l) (fun _ => k) z) <$> call (some (spot z).1)
      else pure (g z)
  | _, .inr a, l => (fun v => (F.ans a l v, F.next a l)) <$> each N fun y => if F.reveals a l y then some <$> call (some y) else pure none,
  fun l => fun
  | .inl z => if F.shown l (spot z).1 then pure False else (· = (spot z).2) <$> call (some (spot z).1)
  | .inr _ => pure False⟩
theorem games_at (b) (s : Option (Fin N) → K) (x l) : fixed s ((F.games l₀ c T g).host b x l) = .pure (F.world c T g b (s ∘ some) x l) := by
  rcases x with z | a
  · simp only [games, world]
    split_ifs with h
    · exact congrArg (fun y => PMF.pure (y, l)) (orc_spot c T g b _ (s ∘ some) z)
    · exact congrArg (fun y => PMF.pure (y, l)) (orc_off c T g (.inl h)).symm
  · refine (fixed_eval s (noDraw_map _ (noDraw_each fun y => by split; exacts [fun _ => trivial, trivial]))).trans ?_
    erw [eval_map, eval_each]
    refine congrArg (fun v => PMF.pure (F.ans a l v, F.next a l)) (funext fun y => ?_)
    simp only [part]; split <;> rfl
theorem games_chance (b) (p : Prog _ (Two (Answer N K C Y) RG) Prop) :
    (F.games l₀ c T g).chance (.random fun _ => unif K) b p (fun a _ => pure a) =
      (mean (unif _) fun s => F.val c T g b s p l₀).toReal := by
  rw [Games.chance, Env.Pr, random_whole (π := unif (Option (Fin N) → K)) fun z F => redraw z F,
    plant (e := some) (Option.some_injective _)]
  refine congrArg _ (mean_congr _ fun s _ => .trans (mean_congr _ fun s' _ => ?_) (mean_const ..))
  rw [← mean_ind_true]
  refine (congrArg (mean · _) (fixed_seq _ (p.serve _ l₀) _)).trans ((mean_bind ..).trans ?_)
  refine (fixed_serve _ id (F.games_at l₀ c T g b _) _ l₀ _).trans ?_
  rw [extend_comp (Option.some_injective _)]
  exact mean_congr _ fun _ _ => mean_pure ..
theorem games_ok : (F.games l₀ c T g).Ok Sum.isLeft Sum.isLeft := by
  refine ⟨?_, ?_, fun s x l h => ?_⟩
  · rintro b (z | _) l h
    · exact ⟨_, by split_ifs; exacts [fun _ => trivial, trivial], rfl⟩
    · cases h
  · rintro l (z | _)
    · simp only [games]; split_ifs; exacts [trivial, fun _ => trivial]
    · trivial
  · rw [games_at, games_at]
    rcases x with z | a
    · refine congrArg (fun y => PMF.pure (y, l)) ?_
      by_cases o : F.shown l (spot z).1
      · simp only [orc]
        rcases z with ⟨x, k⟩ | ⟨⟨c', x⟩, k⟩ <;> simp only [tied, spot] at o ⊢ <;> split_ifs <;> simp_all
      · have : (s ∘ some) (spot z).1 ≠ (spot z).2 := fun e => by
          have h := h.resolve_left (by simp)
          simp only [games, if_neg o] at h
          exact cast ((PMF.mem_support_pure_iff _ _).1 (h ▸ (PMF.mem_support_pure_iff _ _).2 rfl)) e
        rw [orc_off c T g (.inr this), orc_off c T g (.inr this)]
    · rfl
theorem logged_each {Z β : Type} {V : Z → Type} {P : Z → Prop} : ∀ {m} {f : Fin m → Prog Z V β},
    (∀ i, Leaves (fun r => ∀ z ∈ r.2, P z) (logged (f i))) → Leaves (fun r => ∀ z ∈ r.2, P z) (logged (each m f))
  | 0, _, _ => fun _ h => nomatch h
  | _ + 1, _, h => logged_bind _ _ ▸ Hop.leaves_bind (h 0) fun r u => Hop.leaves_bind (P := fun r => ∀ z ∈ r.2, P z)
      (logged_bind _ _ ▸ Hop.leaves_bind (logged_each fun i => h i.succ) fun r' u' z m => u' z (by simpa using m))
      fun r' u' z m => (List.mem_append.1 m).elim (u z) (u' z)
theorem games_hidden : (F.games l₀ c T g).Hidden (.random fun _ => unif K) Sum.isLeft Sum.isLeft (1 / Fintype.card K) := by
  refine cells _ _ _ _ _ _ (Sum.elim (fun z => some (spot z).1) fun _ => none) (fun l x => ∀ u ∈ x, F.shown l u) _ _ _ (by positivity)
    (F.games_ok l₀ c T g).2.1 (fun _ h => by cases h) ?_ ?_ ?_
  · rintro (z | a) l
    · by_cases h : F.shown l (spot z).1
      · simp only [games, h, or_true, if_true]
        exact fun k y hy => hy.elim (fun m u hu => by
          obtain rfl := Option.some.inj ((List.mem_singleton.1 m).symm.trans hu); exact h) id
      · simp only [games, h, or_false, Bool.false_eq_true, if_false]
        exact fun y hy => hy.elim (fun m => by cases m) id
    · refine logged_bind _ _ ▸ Hop.leaves_bind (logged_each (P := fun z => ∀ u ∈ z, F.reveals a l u) fun y => ?_)
        fun r w y hy u hu => F.grows a l u (hy.imp (fun m => w _ (by simpa using m) u hu) (· u hu))
      split
      · exact fun k z m u hu => by obtain rfl := Option.some.inj ((List.mem_singleton.1 m).symm.trans hu); assumption
      · exact fun _ m => nomatch m
  · rintro s l (z | _) h - o
    · simp only [games, if_pos (o _ rfl)]; rfl
    · cases h
  · rintro s l (z | _) h -
    · simp only [games]
      split_ifs
      · simp
      · refine le_of_eq ((mean_congr _ fun v _ => ?_).trans ((mean_ind_eq _ (spot z).2).trans ?_))
        · change PMF.pure _ True = _
          rw [← mean_ind_true, mean_pure]; exact congrArg (ind <| · = _) (@update_self _ _ (_) _ _ _)
        · rw [unif_apply, one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast]
    · cases h
theorem games_event (p : Prog _ (Two (Answer N K C Y) RG) α) : (F.games l₀ c T g).event (.random fun _ => unif K) Sum.isLeft p = 0 := by
  rw [Games.event, Env.Pr, random_whole (π := unif (Option (Fin N) → K)) fun z F => redraw z F]
  refine (congrArg _ ((mean_congr _ fun s _ => Holds.zero ?_).trans (mean_const ..))).trans rfl
  refine (Holds.serve (I := fun u => ¬ u.2) (fun x u hu => ?_) p (s := (l₀, False)) id).bind fun r u => .pure u
  cases x <;> exact (Holds.pure (P := Not) id).bind fun e he => (Holds.any _).bind fun r _ => .pure fun w => Or.elim w hu he
end Face
/-- Two chances that are means of the two worlds are close. -/
theorem close (F : (Fin N → C) → (Fin 1 × Fin N → Y) → Face N K G RG σ) (p : (Fin N → C) → Prog _ (Two (Answer N K C Y) RG) Prop)
    {q d h : ℕ} (hp : ∀ c, Counted Sum.isLeft Sum.isLeft 1 q d h (p c)) {u v : PMF Prop}
    (hu : u True = allOf fun c T g => mean (unif _) fun s => (F c T).val c T g true s (p c) l₀)
    (hv : v True = allOf fun c T g => mean (unif _) fun s => (F c T).val c T g false s (p c) l₀) :
    |(u True).toReal - (v True).toReal| ≤ √(work q d h / Fintype.card K) := by
  have key (c T g) := (hide _ _ _ _ _ ((F c T).games l₀ c T g) _ (p c) (fun a _ => pure a) _ _ 1 q d h _ (by positivity)
    (Quantum.Lifting.tabled_random _ _) ((F c T).games_ok l₀ c T g) ((F c T).games_hidden l₀ c T g) (hp c)).2
  simp only [Face.games_chance, Face.games_event, add_zero, Nat.cast_one, one_mul, mul_one_div] at key
  have top (b c T g) : (mean (unif _) fun s => (F c T).val c T g b s (p c) l₀) ≠ ⊤ := mean_ne_top _ fun _ => mean_ind_le_one _ _
  refine abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 ?_, sub_le_iff_le_add'.2 ?_⟩ <;>
    refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by positivity) ?_ <;> rw [hu, hv] <;>
    refine allOf_le fun c T g => ?_ <;>
    rw [← ENNReal.ofReal_toReal (top true c T g), ← ENNReal.ofReal_toReal (top false c T g),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (Real.sqrt_nonneg _)] <;> refine ENNReal.ofReal_le_ofReal ?_ <;>
    linarith [abs_sub_le_iff.1 (key c T g)]
/-- After key generation. -/
theorem keyed (B : (Fin N → C) × (Fin N → K) → Prog _ (Answer N K C Y) Prop) :
    (rom N K C Y).law ((vrf N K C Y).keygen >>= B) True = allOf fun c T g => mean (unif _) fun s => fixed (tiedAll c T g s) (B (c, s)) True := by
  refine .trans (congrArg (fun p => (rom N K C Y).law p True) ?_) (real_law fun y => B (y.1 0, (y.2 0).1))
  have st : (user N K C Y).start = (fun k => (fun _ => k.1, fun _ => (k.2, k.2))) <$> (vrf N K C Y).keygen :=
    (Law.bind_assoc ..).trans (congrArg _ (funext fun k => congrArg Prog.ret
      (Prod.ext (funext fun i => by rw [Subsingleton.elim i 0]; rfl) (funext fun i => by rw [Subsingleton.elim i 0]; rfl))))
  rw [st, bind_map_left]
/-- Pseudorandomness and prediction from δ. -/
theorem of_delta {Q : Type} {R : Q → Type} {S : System Q R} [Fintype S.Out] [Nonempty S.Out] (M : S.Sim) (E : Env Q R) {e : ℕ → ℝ} {q d : ℕ}
    (H : ∀ h (A : Attacker _ _ _ Prop), A.Caps Sum.isLeft 1 q d h → M.delta E (fun _ => unif _) A.shadow ≤ e h) (h : ℕ) :
    (∀ A : Attacker _ _ S.Tests Prop, A.Caps Sum.isLeft 1 q d h → |S.pseudorandom E (fun _ => unif _) A.shadow| ≤ 2 * e h) ∧
    ∀ m (A : Attacker _ _ _ _), A.Caps Sum.isLeft 1 q d h → S.chance E (S.predicts m) A.shadow ≤ 2 * e h + m / Fintype.card S.Out := by
  have pr (h) (A : Attacker _ _ S.Tests Prop) (hA : A.Caps Sum.isLeft 1 q d h) : |S.pseudorandom E (fun _ => unif _) A.shadow| ≤ 2 * e h := by
    have one (b) : M.delta E (fun _ => unif _) ((S.answers (fun _ => unif _) b).run A.shadow) ≤ e h := by
      obtain ⟨u, same⟩ := ((plays _ _ _ _ _ _ _ _ _).2.2.1 _ _ _ A q d h (((deltaHides _ _ _ _).2 b).2.2 A).2 hA).2 False
      have P := (plays _ Unit _ _ _ Prop _ R Sum.isLeft).2.2.2.2 _ _ same
      rw [System.Sim.delta, System.real, Prog.Same.pr (P.1 _ ()), Prog.Same.pr (P.2 _ ())]
      exact (H _ _ u).trans (by rw [Nat.zero_add])
    linarith [(deltaHides _ _ S fun _ => unif _).1 M E A.shadow, one true, one false]
  refine ⟨pr h, fun n A hA => ?_⟩
  obtain ⟨u, same⟩ := ((plays _ _ _ _ _ _ _ _ _).2.2.1 _ _ _ A q d h ((hiddenIsUnpredictable _ _ _ n).2.2 A).2 hA).2 False
  have P := (plays _ Unit _ _ _ Prop _ R Sum.isLeft).2.2.2.2 _ _ same
  have a := (hiddenIsUnpredictable _ _ S n).1 (fun _ => unif _) (1 / Fintype.card S.Out) E A.shadow (by positivity) fun _ y => by simp
  have b := (pr _ _ u).trans (le_of_eq (by rw [Nat.zero_add]))
  rw [System.pseudorandom, Prog.Same.pr (P.1 _ ()), Prog.Same.pr (P.1 _ ()), mul_one_div] at a
  exact a.trans (add_le_add_left ((le_abs_self _).trans b) _)
end Vrf.Core.Table
