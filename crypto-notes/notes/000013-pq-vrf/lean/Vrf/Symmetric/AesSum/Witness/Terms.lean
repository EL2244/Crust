import Vrf.Symmetric.AesSum.Keyed
import Vrf.Qrom.Witness.Counted
/-! # The terms for cycles and for a second key are needed, and the telling game is pinned -/
noncomputable section
namespace Vrf.Symmetric.AesSum.Witness
open Classical Common Vrf.Core Function Setting
open scoped ENNReal

/-- A perfect cipher, with numbers as inputs. -/
@[reducible] def wideOn (X : Type) [Fintype X] [AddCommGroup X] (xor : ∀ x : X, x + x = 0) (one : X) (step : one ≠ 0) : Setting :=
  { perfectOn X xor one step with In := ℕ }
/-- It hashes the listed inputs until a pair has two equal blocks, requests that value and says yes if it is zero. -/
def hunt {C : Setting} (pk : C.PK) : List C.In → Prog (C.Call ⊕ C.values.Ask) (Two C.Ans C.values.Reply) Prop
  | [] => .ret False
  | x :: l => .ask (.inl (.inr (pk, x))) fun e =>
    if e.1 = e.2 then .ask (.inr (.output x)) fun v => .ret (v = some 0) else hunt pk l
/-- With 16 hashes and one request it meets the premises at t = 3, and gains more than all terms but the one for cycles. -/
def Loops : Prop := ∀ (X : Type) [Fintype X] [AddCommGroup X] xor one step, Fintype.card X = 2 ^ 128 →
  let C := wideOn X xor one step; let A : C.values.Player Prop := (hunt · (List.range 16)); let W := work 0 0 (16 + 1 + 1)
  C.Meets A 0 0 16 1 ∧ 2 * W * (C.N + 2) < C.N ^ 2 ∧
    |prp C.world C.aes (C.teller.run A ())| + C.trees 3 W + C.forest 3 1 < C.sim.delta C.world (fun _ => unif C.X) A
/-- A cipher that ignores its key, which is a bit. -/
abbrev twins (n : ℕ) := fixedOn Bool (Bits n) bits_xor 1 one_ne_zero fun _ x => x
/-- It tests both keys and says yes if exactly one passes. -/
def either (n : ℕ) : (twins n).keyed.tested.Player Prop := fun _ =>
  .ask (.inr (.peek true)) fun a => .ask (.inr (.peek false)) fun b => .ret (a.isSome ≠ b.isSome)
/-- A true test passes the key alone and an ideal one nothing, while the distinguisher's test passes each key that fits. So
the chance of a second key is needed. With one key it is zero. -/
def Twins : Prop := ∀ n, (twins n).Probes (either n) 0 0 0 0 ∧ (twins n).telling (either n) = 1 ∧
  prp (twins n).world (twins n).aes ((twins n).prober.run (either n) ()) = 0 ∧ (twins n).second = 1 ∧ (keyless n).second = 0
/-- Probes counts requests, and a player that makes no test plays the game of the quantum bound. -/
def Untested : Prop := ∀ (C : Setting) (x : C.In), (∀ q d h, ¬ C.Probes (fun _ => .ask (.inr (.output x)) fun _ => .ret True) q d h 0) ∧
  ∀ P : C.PK → C.X × C.X → Option C.X → Prop,
    C.telling (fun pk => .ask (.inl (.inr (pk, x))) fun e => .ask (.inr (.output x)) fun v => .ret (P pk e v)) =
    C.sim.delta C.world (fun _ => unif C.X) fun pk => .ask (.inl (.inr (pk, x))) fun e => .ask (.inr (.output x)) fun v => .ret (P pk e v)
/-- With no layer, a hash of an input counts in h. -/
def Hashes : Prop := ∀ (C : Setting) (x : C.In) q n,
  ¬ C.Meets (fun pk => .ask (.inl (.inr (pk, x))) fun e => .ret (e.1 = 0)) q 0 0 n ∧
  ¬ C.Probes (fun pk => .ask (.inl (.inr (pk, x))) fun e => .ret (e.1 = 0)) q 0 0 n

variable {C : Setting}
/-- The hunt without its request. -/
def scan (pk : C.PK) : List C.In → Prog C.Call C.Ans Prop
  | [] => .ret False
  | x :: l => .ask (.inr (pk, x)) fun e => if e.1 = e.2 then .ret True else scan pk l
theorem scan_misses (pk : C.PK) {l : List C.In} (nd : l.Nodup) (ω T) (hT : ∀ x ∈ l, T (pk, x) = none) :
    mean (lawWith (next (table C.τ C.tab) fun _ => unif (C.X × C.X)) (scan pk l) (ω, T)) (fun r => ind (¬ r.1)) ≤
      (1 - (Fintype.card C.X : ℝ≥0∞)⁻¹) ^ l.length := by
  induction l generalizing T with
  | nil => exact (mean_le_one _ fun _ => ind_le_one _).trans_eq (pow_zero _).symm
  | cons x l ih =>
    obtain ⟨hx, nd⟩ := List.nodup_cons.1 nd
    rw [scan, lawWith, mean_bind, next, ro_none _ (hT x List.mem_cons_self), mean_map, mean_map]
    refine (mean_mono (g' := fun e => ind (¬ e.1 = e.2) * (1 - (Fintype.card C.X : ℝ≥0∞)⁻¹) ^ l.length) _ fun e _ => ?_).trans ?_
    · by_cases h : e.1 = e.2
      · simp only [h, if_true, lawWith, mean_pure]; simp [ind_neg]
      · simp only [h, if_false]
        rw [ind_pos not_false, one_mul]
        exact ih nd _ fun y hy => (@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (fun e => hx (by cases e; exact hy)) _ _).trans (hT y (.tail _ hy))
    · rw [mean_mul_const, List.length_cons, pow_succ']
      refine mul_le_mul_left ?_ _
      rw [mean_unif_prod]
      refine mean_le _ fun a _ => ENNReal.le_sub_of_add_le_left (by simp) ?_
      rw [← unif_apply a, ← mean_ind_eq]
      simpa only [eq_comm (a := a)] using (mean_ind_add_not (unif C.X) (· = a)).le
theorem hunt_calls (pk : C.PK) (l) : Law.Calls C.hashes (hunt pk l) l.length ∧ Law.Calls C.requests (hunt pk l) 1 := by
  induction l with
  | nil => exact ⟨trivial, trivial⟩
  | cons x l ih =>
    refine ⟨⟨Nat.le_add_left .., fun e => ?_⟩, Nat.zero_le _, fun e => ?_⟩ <;> dsimp only <;> split
    exacts [⟨Nat.zero_le _, fun _ => trivial⟩, ih.1, ⟨le_rfl, fun _ => trivial⟩, ih.2]
theorem hunt_ideal (l) : C.world.law ((C.sim.game fun _ => unif C.X).run (hunt · l) ()) True ≤ (Fintype.card C.X : ℝ≥0∞)⁻¹ := by
  have := transfer_one C.τ C.tab (fun _ => unif (C.X × C.X)) ((C.sim.game fun _ => unif C.X).run (hunt · l) ()) ind
    (pure ()) (fun _ => 0) (Fintype.card C.X : ℝ≥0∞)⁻¹ fun ω g => by
      rw [fixed_sim, mean_bind, mean_const, zero_add]
      refine mean_le _ fun pk _ => (mean_map _ _ _).le.trans ?_
      induction l with
      | nil => exact (mean_pure _ _).le.trans (by simp [ind_neg])
      | cons x l ih =>
        show mean (lawWith memo (Prog.via _ (if _ then _ else _)) []) _ ≤ _
        split
        · refine (mean_bind _ _ _).le.trans ((mean_map _ _ _).le.trans (le_trans (mean_mono _ fun v _ => ?_)
            ((mean_ind_eq _ (0 : C.X)).trans (unif_apply _)).le))
          exact (mean_pure _ _).le.trans (ind_mono Option.some.inj)
        · exact ih
  rwa [mean_const, zero_add, mean_ind_true] at this
theorem strip_hunt (G pk f) (l : List C.In) : fixed (gives G pk f) ((hunt pk l).via (strip G)) = fixed G (scan pk l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show fixed _ (Prog.via _ (if (G (.inr (pk, x))).1 = (G (.inr (pk, x))).2 then _ else _)) =
      fixed _ (if (G (.inr (pk, x))).1 = (G (.inr (pk, x))).2 then _ else _)
    split
    · next h => exact congrArg PMF.pure (eq_true (congrArg some ((congrArg (f · + _) h).trans (C.xor _))))
    · exact ih
theorem hunt_real (key : C.K → C.Seed → C.X × C.X) (h : ∀ G k s, C.keyOf G s (C.cipher G k) = key k s) {l : List C.In}
    (nd : l.Nodup) : mean (C.world.law (C.values.bare.run (hunt · l) ())) (fun a => ind (¬ a)) ≤
      (1 - (Fintype.card C.X : ℝ≥0∞)⁻¹) ^ l.length := by
  refine (transfer_one C.τ C.tab _ _ _ (sample (unif (C.K × C.Seed)) >>= fun z => scan (z.2, key z.1 z.2) l)
    (fun a => ind (¬ a)) 0 fun ω g => ?_).trans ?_
  · rw [fixed_bare, add_zero, fixed_real, Hop.fixed_bind, fixed_sample, mean_bind, mean_bind, mean_unif_prod]
    refine mean_mono _ fun k _ => ?_
    rw [fixed_teller, mean_bind]
    exact mean_mono _ fun s _ => le_of_eq (by rw [strip_hunt, h])
  · rw [add_zero, Env.law_sample_seq, mean_bind]
    exact mean_le _ fun z _ => (mean_beside _ _ _ _).le.trans (mean_le _ fun ω _ => scan_misses _ nd ω _ fun _ _ => rfl)
theorem loops : Loops := by
  intro X _ _ xor one step hX C A W
  have N : C.N = 2 ^ 128 := by rw [Setting.N, hX]; norm_num
  have w : W = 18 := by simp [W, work]; norm_num
  refine ⟨classicalMet _ _ 16 1 (fun pk => (hunt_calls pk _).1) fun pk => (hunt_calls pk _).2, by rw [w, N]; norm_num, ?_⟩
  have c : ((Fintype.card C.X : ℝ≥0∞)⁻¹).toReal = 1 / 2 ^ 128 := by simp [C, hX]; norm_num
  have a := ENNReal.toReal_mono (by simp) (hunt_ideal (C := C) (List.range 16))
  have b := ENNReal.toReal_mono (by simp)
    (hunt_real (C := C) (fun k s => (k s, k (s + one))) (fun _ _ _ => rfl) (List.nodup_range (n := 16)))
  rw [List.length_range, ENNReal.toReal_pow, ENNReal.toReal_sub_of_le (by simp [C, hX]) (by simp), c, ← mean_map _ Not ind,
    ← Env.law_map, mean_ind_true] at b
  have e := C.world.pr_not (C.values.bare.run A ())
  rw [c] at a
  rw [show prp C.world C.aes _ = 0 from sub_self _, w, trees, forest, N]
  refine lt_of_lt_of_le (b := 1 - (1 - 1 / 2 ^ 128) ^ 16 - 1 / 2 ^ 128) (by norm_num) (le_trans ?_ (le_abs_self _))
  simp only [System.real, Env.Pr, ENNReal.toReal_one] at *
  linarith
theorem twinsClaim : Twins := fun n => by
  refine ⟨⟨fun _ => ?_, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, ?_, ?_, ?_, ?_⟩
  · exact ((Qrom.counting.2.1 _ _ _ _ _ _).2 _ _ _ _ ((Qrom.counting.2.1 _ _ _ (either n _) _ _).1 0
      ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩)).1 _ _ _ _ zero_le_one le_rfl le_rfl le_rfl
  · rw [Setting.telling, Keyed.telling, System.Sim.delta, System.real, blank_eq, pr_const (c := 1) fun G => ?_, pr_const (c := 0) fun G => ?_]
    · simp
    · rw [fixed_sim, mean_bind]
      exact (mean_congr _ fun pk _ => (mean_map _ _ _).trans ((mean_pure _ _).trans (ind_neg fun h => h rfl))).trans (mean_const _ _)
    · rw [fixed_tested, mean_bind]
      refine (mean_congr _ fun z _ => (mean_pure _ _).trans (ind_pos ?_)).trans (mean_const _ _)
      rcases z with ⟨_ | _, s⟩ <;> simp
  · have z (G) (f : Bits n → Bits n) : mean (fixed (both G f : (x : (twins n).Call ⊕ (twins n).X) → (twins n).Boxed x)
        ((twins n).prober.run (either n) ())) ind = 0 := by
      rw [fixed_prober, fixed_teller, mean_bind]
      refine (mean_congr _ fun s _ => ?_).trans (mean_const _ _)
      rw [strip_tester]
      refine (mean_pure _ _).trans (ind_neg fun h => h ?_)
      show (fit (C := twins n) G _ true).isSome = (fit (C := twins n) G _ false).isSome
      unfold fit
      split
      · next h => rw [if_pos (by exact h)]; rfl
      · next h => rw [if_neg (by exact h)]
    rw [prp_eq, pr_const (c := 0) fun G => ?_, pr_const (c := 0) fun G => ?_, sub_self]
    · simp only [fixed_ideal, mean_bind, z, mean_const]
    · simp only [fixed_real, mean_bind, z, mean_const]
  · refine (pr_const (p := (twins n).other) (c := 1) fun G => ?_).trans rfl
    rw [fixed_other, mean_map]
    exact (mean_congr _ fun z _ => ind_pos ⟨!z.1, by simp, rfl⟩).trans (mean_const _ _)
  · refine (pr_const (p := (keyless n).other) (c := 0) fun G => ?_).trans rfl
    rw [fixed_other, mean_map]
    exact (mean_congr _ fun z _ => ind_neg fun ⟨_, h, _⟩ => h rfl).trans (mean_const _ _)
theorem untested : Untested := fun C x => ⟨fun q d h M => absurd (M.ask (Classical.arbitrary _, 0, 0)).1 (by simp [requests]), fun P => by
  rw [Setting.telling, Keyed.telling, System.Sim.delta, blank_eq]; rfl⟩
theorem blind {Q : Type} {R : Q → Type} {a o : Q → Bool} {j q} {p : Prog Q R Prop} (c : Qrom.Counted a o j q 0 0 p)
    {g g' : (x : Q) → R x} (h : ∀ x, ¬ o x → g x = g' x) : fixed g p = fixed g' p := by
  obtain ⟨p', u, e⟩ := Qrom.Witness.no_layer c
  refine (e.fixed_eq g).trans (Eq.trans ?_ (e.fixed_eq _).symm)
  clear e
  induction p' with
  | ret a => rfl
  | draw q k ih => exact bind_congr_support q fun b hb => ih b (u b hb)
  | ask x k ih =>
    have : ¬ o x := fun e => by simpa [e] using u.1
    show fixed g (k (g x)) = fixed g' (k (g' x))
    rw [← h x this]; exact ih _ (by simpa using u.2 _)
theorem hashesCount : Hashes := fun C x q n => by
  have pk : C.PK := (Classical.arbitrary _, 0, 0)
  let G (b : C.X) : (x : C.Call) → C.Ans x := both (C.tab C.τ.support_nonempty.some) fun _ => (b, 0)
  have ne (h : PMF.pure ((0 : C.X) = 0) = PMF.pure (C.one = 0)) : False :=
    C.step (((PMF.mem_support_pure_iff _ _).1 (h ▸ (PMF.mem_support_pure_iff _ _).2 rfl)).mp rfl)
  refine ⟨fun M => ne (blind (M.counted pk) (g := both (G 0) (gives (G 0) pk id)) (g' := both (G C.one) (gives (G 0) pk id)) ?_),
    fun M => ne (blind (M.counted pk) (g := both (G 0) (givesT (G 0) pk id some)) (g' := both (G C.one) (givesT (G 0) pk id some)) ?_)⟩
  all_goals
    rintro ((x | x) | x) h
    exacts [rfl, (h rfl).elim, rfl]
theorem terms : Loops ∧ Twins ∧ Untested ∧ Hashes := ⟨loops, twinsClaim, untested, hashesCount⟩
end Vrf.Symmetric.AesSum.Witness
