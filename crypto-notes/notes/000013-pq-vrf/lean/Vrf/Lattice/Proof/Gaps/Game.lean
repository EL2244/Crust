import Vrf.Lattice.Proof.Gaps.Keys
/-! # The two games -/
noncomputable section
namespace Vrf.Lattice.Gaps
open Classical Common Common.Hop Vrf.Core Vrf.Qrom Function
open scoped ENNReal
variable {P : Params} {rule : Rule} {e₁ e₂ : ℝ}

theorem Meets.gapAt_le (h : Meets P e₁ e₂) (hr : Precise P rule) (x rnd) :
    (scheme P rule).gapAt (rom P) x rnd ≤ 2⁻¹ ^ e₁ + 2⁻¹ ^ e₂ + 2⁻¹ ^ 169 := by
  have := h.game_le hr zero_le_one (fun k => (scheme P rule).fails true k.pk (k, k) x rnd) fun k T hk => by
    have := search (p := pure x) ((closed _ _ _ _ _ _).1 0 trivial) _ fun g =>
      le_trans (by exact hk.gap h.sized h.correct g x rnd) (mean_pure _ _).ge
    simpa [work] using this
  refine le_of_eq_of_le (congrArg (rom P).Pr ?_) (this.trans_eq (one_mul _))
  simp only [keygen, LawfulMonad.bind_assoc, pure_bind]

section
variable {Q Z σ α : Type} {R : Q → Type} {V : Z → Type}
/-- A host whose answers on the table g are the functions a. -/
theorem serve_le (g : (z : Z) → V z) (host : (x : Q) → σ → Prog Z V (R x × σ)) (a : (x : Q) → R x) {Inv : σ → Prop}
    (h : ∀ x s, Inv s → ∃ s', Inv s' ∧ fixed g (host x s) = .pure (a x, s')) {φ : α × σ → ℝ≥0∞} {ψ : α → ℝ≥0∞}
    (l : ∀ y s, Inv s → φ (y, s) ≤ ψ y) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    mean (fixed g (p.serve host s)) φ ≤ mean (fixed a p) ψ := by
  induction p generalizing s with
  | ret y => exact (mean_pure _ _).trans_le ((l y s hs).trans (mean_pure _ _).ge)
  | draw m k ih => simp only [Prog.serve, fixed, mean_bind]; exact mean_mono _ fun b _ => ih b hs
  | ask x k ih =>
    obtain ⟨s', i, e⟩ := h x s hs
    rw [Prog.serve, ← bind_eq, Hop.fixed_bind, e, PMF.pure_bind]; exact ih _ i
theorem fixed_via (g : (z : Z) → V z) {f : (x : Q) → Prog Z V (R x)} {a : (x : Q) → R x} (h : ∀ x, fixed g (f x) = .pure (a x))
    (p : Prog Q R α) : fixed g (p.via f) = fixed a p := by
  induction p with
  | ret y => rfl
  | draw m k ih => exact congrArg m.bind (funext ih)
  | ask x k ih => rw [Prog.via, ← bind_eq, Hop.fixed_bind, h, PMF.pure_bind]; exact ih _
theorem own_of_sends {o : Q → Bool} {m : Z → Bool} {f : (x : Q) → Prog Z V (R x)} (hf : ∀ x, Law.Calls m (f x) 1) {p : Prog Q R α} {N : ℕ}
    (h : Law.Calls (!o ·) p N) : Law.Own o m (fun x (s : Unit) => (·, s) <$> f x) p () N := by
  induction p generalizing N with
  | ret y => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    rw [Law.Own]
    split_ifs with c
    · exact fun r => ih r (by simpa [c] using h.2 r)
    · have c : o x = false := by simpa using c
      have h₁ : 1 ≤ N := by simpa [c] using h.1
      exact Law.spends_map.2 (Law.spends_of_calls (hf x) h₁ fun r n l => ih r (Law.calls_mono (h.2 r) (by simp [c]; omega)))
end

/-- One user, who may be asked for the seed. -/
abbrev user (P : Params) (rule : Rule) := (scheme P rule).system ((scheme P rule).lasting 1 true)
variable (rule) (k : SecretKey P) (T : Bytes → Option P.Stream)
/-- The game's answers, each from one cell at most. -/
def reply : (c : Bytes ⊕ (user P rule).Ask) → Cells P (Two (fun _ => P.Stream) (user P rule).Reply c)
  | .inl z => Regroup.read (loc P k.pk) T z
  | .inr (.output e) => (fun c => some (eval (spread k T fun _ => c) (evaluate P k e.2))) <$> call (.inl e.2)
  | .inr (.act (.prove _ x a)) => (fun c => eval (spread k T fun _ => c) (prove rule k x a)) <$> call (.inl x)
  | .inr (.act (.corrupt _)) => pure (some k)
  | .inr (.peek p) => p.elim
theorem reads_read (z) : Reads all Sum.isLeft (Regroup.read (loc P k.pk) T z) 1 := by
  unfold Regroup.read; cases T z
  exacts [⟨rfl, Bool.toNat_le _, fun _ => trivial⟩, trivial]
theorem reply_calls : ∀ c, Law.Calls Sum.isLeft (reply rule k T c) 1
  | .inl z => by
    show Law.Calls _ (Regroup.read (loc P k.pk) T z) 1
    unfold Regroup.read; cases T z
    exacts [⟨Bool.toNat_le _, fun _ => trivial⟩, trivial]
  | .inr (.output _) | .inr (.act (.prove ..)) => ⟨le_rfl, fun _ => trivial⟩
  | .inr (.act (.corrupt _)) => trivial
theorem noDraw_reply : ∀ c, NoDraw (reply rule k T c)
  | .inl z => by
    show NoDraw (Regroup.read (loc P k.pk) T z)
    unfold Regroup.read; cases T z
    exacts [fun _ => trivial, trivial]
  | .inr (.output _) | .inr (.act (.prove ..)) => fun _ => trivial
  | .inr (.act (.corrupt _)) => trivial
/-- The attacker with these answers is counted: one call for each of its calls and requests. -/
theorem counted_reply {I α : Type} [Nonempty α] (A : Quantum.Attacker I _ (Two _ (user P rule).Reply) α) {q d h N : ℕ}
    (cA : A.Caps Sum.isLeft 1 q d h) (sA : Sends Sum.isLeft A.shadow N) (i : I) :
    Counted all Sum.isLeft 1 q d (h + N) ((A.shadow i).via (reply rule k T)) := by
  have := (enters _ _ _ _ A _ _ _ _ _ cA).2 Unit _ α _
    ⟨Unit, fun _ => pure (i, ()), fun x s => (·, s) <$> reply rule k T x, fun a _ => pure a⟩ all Sum.isLeft 1 0 N 0 ()
    (fun x s hx => by
      obtain ⟨z, rfl⟩ := Sum.isLeft_iff.1 hx
      exact ⟨_, reads_read k T z, rfl⟩)
    (own_of_sends (reply_calls rule k T) (sA i)) fun _ _ => trivial
  simp only [Quantum.Code.run, pure_bind, serve_still, bind_map_left, bind_pure] at this
  convert this using 1; omega
variable {rule k T}
theorem Keyed.host (h : Keyed k T) (hP : P.Sized) (g c) (s : (user P rule).State) (hs : s.1 = (fun _ => k.pk) ∧ s.2.1 = fun _ => (k, k)) :
    ∃ s' : (user P rule).State, (s'.1 = (fun _ => k.pk) ∧ s'.2.1 = fun _ => (k, k)) ∧
      fixed (spread k T g) ((user P rule).host c s) = .pure (eval g (reply rule k T c), s') := by
  obtain ⟨pub, keys, log⟩ := s
  obtain ⟨rfl, rfl⟩ : pub = (fun _ => k.pk) ∧ keys = fun _ => (k, k) := hs
  have near x t d (l : d.length ≤ room P) : spread k T g (hashIn P k.pk x t d) = spread k T (fun _ => g (.inl x)) (hashIn P k.pk x t d) := by
    rw [h.hash _ _ _ l, h.hash _ _ _ l]
  rcases c with z | e | (⟨i, x, a⟩ | i) | p
  · refine ⟨(_, _, log), ⟨rfl, rfl⟩, ?_⟩
    have : eval g (reply rule k T (.inl z)) = spread k T g z := by
      show eval g (Regroup.read (loc P k.pk) T z) = _
      unfold spread Regroup.read Regroup.whole; cases T z <;> rfl
    rw [this]; rfl
  · refine ⟨(_, _, ⟨.output e, eval g (reply rule k T (.inr (.output e)))⟩ :: log), ⟨rfl, rfl⟩, ?_⟩
    simp only [System.host, Hop.fixed_map, fixed_evaluate, PMF.pure_map, evaluate_congr (near e.2)]
    rfl
  · refine ⟨(_, _, ⟨.act (.prove i x a), eval g (reply rule k T (.inr (.act (.prove i x a))))⟩ :: log), ⟨rfl, rfl⟩, ?_⟩
    simp only [System.host, Hop.fixed_map, fixed_prove, PMF.pure_map, prove_congr (near x) hP,
      update_eq_self_iff.2 rfl]
    rfl
  · exact ⟨(_, _, ⟨.act (.corrupt i), some k⟩ :: log), ⟨rfl, rfl⟩, rfl⟩
  · exact p.elim

/-- The game is won with at most the mean over keys of W times the share, cut at 1. -/
theorem gaps_le_of (hP : P.Sized) (hC : Correct) (A : Quantum.Attacker _ _ (Two _ (user P rule).Reply) _) {q d n N : ℕ}
    (cA : A.Caps Sum.isLeft 1 q d n) (sA : Sends Sum.isLeft A.shadow N) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ seed, overKeys (P := P) seed (fun k => min 1 (.ofReal (work q d (n + N + 1)) * share rule k)) ≤ .ofReal c) :
    (user P rule).chance (rom P) (Scheme.gaps _ fun _ _ => True) A.shadow ≤ c := by
  have := game_le_of hc h (fun k =>
    (A.shadow fun _ => k.pk).serve (user P rule).host (fun _ => k.pk, fun _ => (k, k), []) >>= fun r =>
      Scheme.gaps ((scheme P rule).lasting 1 true) (fun _ _ => True) r.1 r.2) fun k T hk => le_min (mean_le_one _ ind_le_one) <| by
    have : Nonempty (Fin ((scheme P rule).lasting 1 true).n × (scheme P rule).In × (scheme P rule).Aux) :=
      ⟨((0 : Fin 1), ⟨[], by simp⟩, fun _ => 0)⟩
    have c := ((closed _ _ _ _ _ _).2 _ _ _ _ (counted_reply rule k T A cA sA fun _ => k.pk)).2.2.1 _
      (fun y => pure y.2.1) 0 fun _ => trivial
    refine (search (rule := rule) (k := k) c _ fun g => ?_).trans_eq (by simp)
    rw [Hop.fixed_bind, Hop.fixed_bind, mean_bind, mean_bind, fixed_via g fun x => fixed_eval g (noDraw_reply rule k T x)]
    refine serve_le _ _ _ (hk.host hP g) (fun y s hs => ?_) _ ⟨rfl, rfl⟩
    simp only [Scheme.gaps, hs.1, hs.2, Hop.fixed_map, mean_map, true_and]
    exact le_trans (by exact hk.gap hP hC g _ _) (mean_pure _ _).ge
  refine le_of_eq_of_le (congrArg (rom P).Pr ?_) this
  have one {β : Type} (a : β) : (Fin.cons a Fin.elim0 : Fin 1 → β) = fun _ => a := funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
  simp only [Quantum.Code.run, System.game, each_succ, each_zero, keygen, map_eq_pure_bind, LawfulMonad.bind_assoc, pure_bind, one]
theorem Meets.gaps_le (h : Meets P e₁ e₂) (hr : Precise P rule) (A : Quantum.Attacker _ _ (Two _ (user P rule).Reply) _) {q d n N : ℕ}
    (cA : A.Caps Sum.isLeft 1 q d n) (sA : Sends Sum.isLeft A.shadow N) :
    (user P rule).chance (rom P) (Scheme.gaps _ fun _ _ => True) A.shadow ≤
      work q d (n + N + 1) * (2⁻¹ ^ e₁ + 2⁻¹ ^ e₂ + 2⁻¹ ^ 169) := by
  have hW : 0 ≤ work q d (n + N + 1) := sq_nonneg _
  refine gaps_le_of h.sized h.correct A cA sA (by positivity) fun seed => ?_
  refine (mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ => min_le_right ..).trans ?_
  simp only [mean_mul, ENNReal.ofReal_mul hW]
  exact mul_le_mul_right (h.share_le hr seed) _
end Vrf.Lattice.Gaps
