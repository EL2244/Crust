import Vrf.Symmetric.Secret.Proof.Bridge
import Vrf.Symmetric.AnyKey.Proof.Crate
import Vrf.Symmetric.Ideal.Main
/-! # A search over all keys wins both games on Ascon's permutation

The games count calls and not time. So the bridges have content at the named reductions alone, and the assumption is on their time. -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Vole Qrom
open Common hiding beside right
open scoped ENNReal
variable {G Z W P K : Type} {RG : G → Type} {V : Z → Type}
namespace Frame
variable (F : Frame RG V W K)
/-- It reads what the public key names, takes a key that opens it, and hands in that key's value at x as a guess. Then it asks for the value. -/
def search (x : F.In) (y₀ : F.Val) : F.keyed.values.guessing.Player (List K) := fun pk => do
  let y ← left (F.truth.at' pk x)
  .ask (.inr (.act (.inr (x, y.getD y₀)))) fun _ => .ask (.inr (.output x)) fun _ => .ret []
/-- It compares that value with the owner's. -/
def checks (x : F.In) : F.keyed.tested.Player Prop := fun pk => do
  let y ← left (F.truth.at' pk x); .ask (.inr (.output x)) fun v => .ret (y = v)
/-- The chance that a new public key has two openings. -/
def twin (E : Env (G ⊕ Z) (Two RG V)) : ℝ := E.Pr (F.keygen >>= fun y => F.twice y.1)
end Frame
/-- In each frame the search wins unless the public key has two openings, or a uniform value happens to agree. -/
def Searched : Prop := Each fun F _ Γ E => ∀ good x, F.Honest Γ good → (∀ y₀, 1 - F.twin E ≤ F.keyed.listing E (F.search x y₀)) ∧
  ∀ ω η (ρ : ℝ), 0 ≤ ρ → (∀ y, η y ≤ .ofReal ρ) → 1 - F.twin E - ρ ≤ F.keyed.telling E ω η (F.checks x)

theorem serve_oracles {Q M σ Q' α : Type} {R : Q → Type} {RM : M → Type} {R' : Q' → Type} {h : (x : Q ⊕ M) → σ → Prog Q' R' (Two R RM x × σ)}
    {f : (x : Q) → Prog Q' R' (R x)} (e : ∀ x s, h (.inl x) s = (·, s) <$> f x) (p : Prog Q R α) (s : σ) :
    (left p).serve h s = (·, s) <$> p.via f := by
  rw [left, serve_via]; simp only [serve_call, e]; rw [serve_still]
theorem sure_or (F : Frame RG V W K) {rel} {Γ : Nizk.System rel V P K} {good} (H : F.Honest Γ good) {E} (hE : Math.Steady E) (x)
    (T : F.PK × F.Key → Option F.Val → F.Val → Prop) (hT : ∀ y v, T y (some v) v) :
    1 - F.twin E ≤ E.Pr (F.keygen >>= fun y => F.truth.at' y.1 x >>= fun t => T y t <$> F.keyed.value y.1 y.2 x) := by
  refine sub_le_iff_le_add.2 (le_trans (by rw [Math.pr_pure, if_pos trivial]) ((hE.pr_le_add (p := pure True) le_rfl fun g => ?_).trans_eq (add_zero _)))
  simp only [Math.fixed_seq, ← mean_ind_true, mean_bind, ENNReal.ofReal_zero, add_zero, ← mean_add, fixed_eq_val _ (F.truth.plain ..),
    Math.fixed_map, fixed_eq_val _ (F.noDraw_value ..), Frame.twice, fixed_eq_val _ (F.plain.1 _), mean_map, mean_pure, Math.fixed_pure, ind_true]
  refine one_le_mean fun y hy => (ind_pos ?_).ge.trans (ind_or_le ..)
  have o := (H g).1 y hy
  have ex : ∃ k, F.opens y.1 (val g (F.read y.1)) k := ⟨_, o⟩
  refine or_iff_not_imp_right.2 fun n => ?_
  have : F.fn ex.choose = F.fn y.2 := by_contra fun ne => n ⟨_, _, ne, ex.choose_spec, o⟩
  simp only [Frame.truth, val_bind, val_left, val_map, val_pure, dif_pos ex, this]
  exact hT ..
theorem searched : Searched := fun G Z W P K RG V F rel Γ E hE good x H => by
  refine ⟨fun y₀ => (sure_or F H hE x (fun y t v => F.keyed.offset y.2 ∈ ([] : List K) ∨
    F.keyed.Early [⟨.output x, some v⟩, ⟨.act (.inr (x, t.getD y₀)), ()⟩]) fun y v =>
      .inr ⟨x, v, [], List.suffix_cons .., ⟨fun ⟨_, _, h⟩ => h, by simp⟩, List.mem_cons_self⟩).trans_eq (congrArg E.Pr ?_),
    fun ω η ρ h0 hρ => le_trans (sub_le_sub ((sure_or F H hE x (fun _ t v => t = some v) fun _ _ => rfl).trans_eq (congrArg E.Pr ?_)) ?_) (le_abs_self _)⟩
  · simp only [System.game, Quantum.Code.run, bind_map_left, Frame.search, serve_seq]
    refine bind_congr fun y => ?_
    rw [serve_oracles (f := call) (fun _ _ => rfl), via_self, bind_map_left, LawfulMonad.bind_assoc]
    refine bind_congr fun t => ?_
    show _ = ((fun r => (r, y.1, y.2, ⟨.output x, r⟩ :: [⟨.act (.inr (x, t.getD y₀)), ()⟩])) <$> some <$> F.keyed.value y.1 y.2 x >>=
      fun r => pure (([] : List K), r.2)) >>= fun r => F.keyed.lists r.1 r.2
    simp only [Keyed.lists, bind_pure_comp, Functor.map_map]
  · simp only [System.bare, Quantum.Code.run, bind_map_left, Frame.checks, serve_seq]
    refine bind_congr fun y => ?_
    rw [serve_oracles (f := call) (fun _ _ => rfl), via_self, bind_map_left, LawfulMonad.bind_assoc]
    refine bind_congr fun t => ?_
    show _ = ((·, y) <$> some <$> F.keyed.value y.1 y.2 x >>= fun r => pure (t = r.1, r.2)) >>= fun r => pure r.1
    simp only [bind_pure_comp, Functor.map_map]
  · have e : ((F.keyed.blank ω).game fun _ => η).run (F.checks x) () =
        sample ω >>= fun pk => F.truth.at' pk x >>= fun t => sample η >>= fun v => pure (t = some v) := by
      refine congrArg (Prog.draw ω) (funext fun pk => ?_)
      show aside _ ((F.checks x pk).serve ((F.keyed.blank ω).game fun _ => η).host ((), []) >>= fun r => pure r.1) = F.truth.at' pk x >>= _
      erw [Frame.checks, serve_seq, serve_oracles (h := ((F.keyed.blank ω).game fun _ => η).host) (f := fun c => call (Sum.inl c)) (fun _ _ => rfl), bind_map_left, LawfulMonad.bind_assoc]
      exact (Normal.bind_aside ..).symm
    rw [e]
    refine hE.one fun g => ?_
    rw [Math.fixed_pr]
    refine ENNReal.toReal_le_of_le_ofReal h0 ?_
    simp only [Math.fixed_seq, ← mean_ind_true, mean_bind, Math.fixed_sample, Math.fixed_pure, mean_pure]
    refine mean_le _ fun pk _ => mean_le _ fun t _ => ?_
    cases t with
    | none => exact mean_le _ fun _ _ => (ind_neg nofun).trans_le zero_le
    | some b => exact (mean_mono _ fun a _ => ind_mono fun h => (Option.some.inj h).symm).trans ((mean_ind_eq η b).trans_le (hρ b))

namespace AsconVrf
variable {In Z' : Type} {V' : Z' → Type} {X : Keys.Expand T V'} {e : (z : Z') → Prog Z V (V' z)}
/-- A player that never calls the permutation. -/
def above {M α : Type} {RM : M → Type} (p : Prog ((Hash In ⊕ Z) ⊕ M) (Two (Two (Ans X In) V) RM) α) :
    Prog (Calls In Z ⊕ M) (Two (OnP (V := V) X In) RM) α := p.via fun | .inl c => left (left (call c)) | .inr m => right (call m)
variable (X e) in
/-- With no call of P, two hashes to points and one request, the search wins both games at Ascon's permutation beside the oracles E,
and neither at an ideal one beside the side world E₀. -/
def WinsBoth (E : Env _ (Two (Ans X In) V)) (E₀ : Env Z V) : Prop := ∀ he h₁ h₂ x,
  let F := frame X In e he h₁ h₂; let C := keyedOn X In e; let E' := beside E (.fixed (both Ascon.P)); let I := idealWorld X In E₀
  let B : C.values.guessing.Player _ := fun pk => above (F.search x (0 : Block) pk); let D : C.tested.Player _ := fun pk => above (F.checks x pk)
  Budget B 0 0 0 0 0 3 1 ∧ Budget D 0 0 0 0 0 3 1 ∧ 1 - 1 / 2 ^ 130 ≤ C.listing E' B ∧ C.listing I B ≤ 1 / 2 ^ 124 ∧
    1 - 1 / 2 ^ 130 ≤ C.telling E' (unif _) (unif _) D ∧ C.telling I (unif _) (unif _) D ≤ 1 / 2 ^ 124
/-- **The search wins,** for the crate and with hashed trees. -/
def SearchWins : Prop := ∀ In : Type,
  (∀ u : Setting, WinsBoth expand (shared (params In u)) (aesWorld In u) (Cipher.ideal _)) ∧ ∀ G c s, WinsBoth direct (·.elim) (hashWorld In G c s) (.random Pt.law)

theorem computed_above {M α : Type} {RM : M → Type} (p : Prog _ (Two (Two (Ans X In) V) RM) α) : computed X In (above p) = p := by
  rw [computed, above, via_via]
  refine (congrArg (Prog.via · p) (funext fun c => ?_)).trans (via_self p)
  cases c <;> rfl
theorem calls_above {M α β : Type} {RM : M → Type} {o : Calls In Z ⊕ M → Bool} {m} (ho : ∀ c, o (.inl (.inl c)) = m c) {p : Prog _ _ β} {k}
    (hp : Law.Calls m p k) {f : β → Prog _ (Two (Two (Ans X In) V) RM) α} {n} (hf : ∀ y, Law.Calls o (above (f y)) (n - k))
    (hk : k ≤ n := by omega) : Law.Calls o (above (left p >>= f)) n := by
  rw [above, via_bind, left, via_via]
  exact Hop.calls_le (Nizk.calls_via_one (fun c => by exact ⟨(congrArg _ (ho c)).le, fun _ => trivial⟩) hp) hf (by omega)
/-- A proof system that refuses all. -/
def refusing : Nizk.System (fun (_ : St In) (_ : Bits Wit) => True) V Unit (Bits (Fin 128)) :=
  { prove := fun _ _ => pure none, verify := fun _ _ => pure false, once := False, σ := Unit, start := (), set := fun _ _ => none,
    simulate := fun _ u => pure (none, u), secret := (· ∘ .inl), guess := fun _ _ => [], extract := fun _ _ _ => none }
theorem wins {E E₀} (hE : Math.Steady E) (h₀ : Whole E₀) (hf : fat X In e E₀ ≤ 1 / 2 ^ 234) {j} (hj : j ≤ 320)
    (c₁ : ∀ d, Law.Calls all ((X.x₁ d).via e) j) (c₂ : ∀ d, Law.Calls all ((X.x₂ d).via e) j)
    (amb : ∀ he h₁ h₂ (e' : Effort) A, e'.Fits all (A ()) → Core.Short 1 A →
      (frame X In e he h₁ h₂).ambiguous refusing E A ≤ e'.work (2 * 1) * (1.01 / 2 ^ 141)) :
    WinsBoth X e E E₀ := fun he h₁ h₂ x => by
  intro F C E' I B D
  have z (pk) : Law.Calls (fun _ => false) (F.truth.at' pk x) 0 := calls_none _ fun _ => rfl
  have two (pk) : Law.Calls (Sum.elim points fun _ => false) (F.truth.at' pk x) 2 :=
    Hop.calls_add (m := 1) (point_costs.read _) fun _ => by exact ⟨le_rfl, fun _ => trivial⟩
  have up {Q α} {R : Q → Type} {a o : Q → Bool} {p : Prog Q R α} {h} (c : Law.Calls o p h) : Counted a o 1 0 0 h p :=
    (Counted.classical c).mono zero_le_one le_rfl le_rfl le_rfl
  have r {S} (c : Hash In ⊕ Z) : onH (X := X) (V := V) (S := S) (.inl (.inl c)) = Sum.elim points (fun _ => false) c := by
    rcases c with ((_ | _ | _) | _) | _ <;> rfl
  have b₁ (pk) : Law.Calls onP (B pk) 0 := calls_above (fun _ => rfl) (z pk) fun _ => by exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have b₂ (pk) : Law.Calls onH (B pk) 3 := calls_above r (two pk) fun _ => by exact ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have b₃ (pk) : Law.Calls requests (B pk) 1 := calls_above (fun _ => rfl) (z pk) fun _ => by exact ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have b₄ (pk) : Law.Calls guesses (B pk) 1 := calls_above (fun _ => rfl) (z pk) fun _ => by exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have bD : Budget D 0 0 0 0 0 3 1 := ⟨fun pk => up (calls_above (fun _ => rfl) (z pk) fun _ => by exact ⟨le_rfl, fun _ => trivial⟩),
    fun pk => up (calls_above r (two pk) fun _ => by exact ⟨le_rfl, fun _ => trivial⟩),
    fun pk => calls_above (fun _ => rfl) (z pk) fun _ => by exact ⟨le_rfl, fun _ => trivial⟩⟩
  have tw : F.twin E ≤ 645 * (1.01 / 2 ^ 141) := by
    refine le_trans (le_of_eq (congrArg E.Pr ?_)) ((amb he h₁ h₂ (.classical 643) (fun _ => (fun y => [(y.1, x, (0 : Block), ())]) <$> F.keygen)
      (Law.calls_map.2 fun s _ k _ => Law.calls_map.2 ?_) (Hop.leaves_map _ fun _ => le_rfl)).trans_eq (by norm_num [Effort.work]))
    · simp only [bind_map_left, anyOf, List.foldr, pure_bind, or_false, bind_pure]; rfl
    · have one (z) : Law.Calls all (run (In := In) e (X.hash _ z)) 1 := ⟨le_rfl, fun _ => trivial⟩
      have rt {α} {p : Prog Z V α} (c : Law.Calls all p j) : Law.Calls all (right (R := Ans X In) p) j :=
        Nizk.calls_via_one (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) c
      simp only [Keys.Expand.commit, run_bind, run_right]
      exact Hop.calls_le (one _) (fun _ => Hop.calls_add (Hop.calls_add (one _) fun _ => rt (c₁ _)) fun _ =>
        Hop.calls_add (m := 0) (Hop.calls_add (one _) fun _ => rt (c₂ _)) fun _ => trivial) (by omega)
  obtain ⟨s₁, s₂⟩ := searched _ _ _ _ _ _ _ F _ refusing E hE _ x (honest X e he h₁ h₂ refusing (fun _ => True) (fun _ _ _ _ => trivial) fun _ => rfl)
  obtain ⟨a₁, a₂⟩ := Ideal.Main.atAscon _ _ _ _ X In e he h₁ h₂ E
  have bB : Budget B 0 0 0 0 0 3 1 := ⟨fun pk => up (b₁ pk), fun pk => up (b₂ pk), b₃⟩
  have w : Core.work ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) (3 + 2 : ℕ) = 5 := by norm_num [Core.work]
  refine ⟨bB, bD, ?_, (Ideal.Main.asconListing _ _ _ _ X In e E₀ he h₁ h₂ h₀ B _ _ _ _ _ _ _ 1 0 bB b₄
    fun pk => Nizk.leaves_via (Hop.leaves_bind (Hop.leaves_true _) fun _ _ => by exact fun _ _ => le_rfl) _).trans ?_, ?_,
    (Ideal.Main.asconTelling _ _ _ _ X In e E₀ he h₁ h₂ h₀ D _ _ _ _ _ _ _ bD).trans ?_⟩
  · rw [a₁]; simp only [B, computed_above]; exact le_trans (by linarith [show 645 * (1.01 / 2 ^ 141) ≤ (1 / 2 ^ 130 : ℝ) by norm_num]) (s₁ _)
  · refine (add_le_add (add_le_add (add_le_add le_rfl hf) le_rfl) le_rfl).trans ?_
    rw [w]
    set_option exponentiation.threshold 600 in norm_num [Ideal.split, rare, load]
  · rw [a₂]; simp only [D, computed_above]
    refine le_trans ?_ (s₂ _ _ (1 / 2 ^ 200) (by positivity) fun y => ?_)
    · linarith [show 645 * (1.01 / 2 ^ 141) + 1 / 2 ^ 200 ≤ (1 / 2 ^ 130 : ℝ) by norm_num]
    · rw [unif, PMF.uniformOfFintype_apply, card_block, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two]
      simp only [Nat.cast_pow, Nat.cast_ofNat, ENNReal.ofReal_ofNat]
      exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by norm_num))
  · refine (add_le_add (add_le_add (min_le_left ..) le_rfl) hf).trans ?_
    rw [w]
    set_option exponentiation.threshold 600 in norm_num [Ideal.split, rare, load]
theorem searchWins : SearchWins := fun In => ⟨fun u => wins (steady_of_tabled (Proof.whole_tabled (whole_aes u) all)) whole_ideal
    ((Ideal.Main.thin In).2 _) (le_of_eq (mul_one _)) (stream_calls _ _ 1 fun _ => le_rfl) (stream_calls _ _ 1 fun _ => le_rfl) fun _ _ _ e A =>
    ambiguous_le (Keys.theoremACounter _ _ _ _ _ _) _ _ _ (Proof.whole_tabled (Proof.whole_beside (Proof.whole_random _)
      (Proof.whole_table ..)) _) via_apart (fun | .inl _ | .inr (.inl _) | .inr (.inr (.inl _)) | .inr (.inr (.inr _)) => reads_call rfl le_rfl)
      (fun _ => rfl) (fun | .inl _ => rfl) _ e 1 A,
  fun G c s => by
    rw [hashWorld, rom_eq]
    exact wins (steady_of_tabled (Normal.tabled_beside (tabled_keys direct) _)) (Proof.whole_random _) ((Ideal.Main.thin In).1 _ _ _) (Nat.zero_le _)
      (fun _ => trivial) (fun _ => trivial) fun _ _ _ e A f l => (ambiguous_le (Keys.theoremA.2 _ _ _ _ (.pure ()) fun _ _ => ()) _ _ _
        (Quantum.Lifting.tabled_random ..) (Via.left.onLeft _) (fun | .inl _ | .inr _ => reads_call rfl le_rfl) (fun _ => rfl) (·.elim) _ e 1 A f l).trans
        (mul_le_mul_of_nonneg_left (by norm_num) (e.work_nonneg _))⟩
end AsconVrf
end Vrf.Symmetric
