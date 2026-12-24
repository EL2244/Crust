import Vrf.Symmetric.AesSum.Witness.Ideal
/-! # Broken ciphers lose, each way to win counts, and late guesses do not -/
noncomputable section
namespace Vrf.Symmetric.AesSum.Witness
open Classical Common Vrf.Core Function Setting
open scoped ENNReal

section
variable (K X : Type) [Fintype K] [Nonempty K] [Fintype X] [AddCommGroup X] (xor : ∀ x : X, x + x = 0) (one : X) (step : one ≠ 0)
/-- A cipher that is a fixed function e, and one input. -/
@[reducible] def fixedOn (e : K → X → X) : Setting where
  Q := Empty
  R _ := Unit
  Ω := Unit
  K := K
  X := X
  Seed := X
  In := Unit
  xor := xor
  τ := .pure ()
  tab _ _ := ()
  enc k x := pure (e k x)
  base s := pure s
  one := one
  step := step
  plain := ⟨fun _ _ => trivial, fun _ => trivial⟩
abbrev perfectOn : Setting := fixedOn (Equiv.Perm X) X xor one step fun k x => k x
end
theorem bits_xor {n : ℕ} (x : Bits n) : x + x = 0 := funext fun i => CharTwo.add_self_eq_zero (x i)
/-- A cipher with no key, and one whose key is a whole permutation. -/
abbrev keyless (n : ℕ) := fixedOn Unit (Bits n) bits_xor 1 one_ne_zero fun _ x => x
abbrev perfect (n : ℕ) := perfectOn (Bits n) bits_xor 1 one_ne_zero
variable {C : Setting}
abbrev Plays (C : Setting) (α : Type) := Prog (C.Call ⊕ C.Sys.Ask) (Two C.Ans C.Sys.Reply) α
def hashAt (pk : C.PK) (x : C.In) (k : C.X × C.X → Plays C C.Word) : Plays C C.Word := .ask (.inl (.inr (pk, x))) k
def askAt (x : C.In) (k : Option C.X → Plays C C.Word) : Plays C C.Word := .ask (.inr (.output x)) k
def guessAt (x : C.In) (v : C.X) (k : Plays C C.Word) : Plays C C.Word := .ask (.inr (.act (.inr (x, v)))) fun _ => k
abbrev wins (C : Setting) (A : C.Sys.Player C.Word) := C.Sys.chance C.world C.lists A
/-- With no key, one hash gives the value, which wins in the list and as an early guess. -/
def Keyless : Prop := ∀ n, wins (keyless n) (fun pk => hashAt pk () fun e => .ret ([], (), [e.1 + e.2])) = 1 ∧
  wins (keyless n) (fun pk => hashAt pk () fun e => guessAt () (e.1 + e.2) (askAt () fun _ => .ret ([], (), []))) = 1
/-- A value that was requested first wins neither in the list nor as a guess, and an empty word loses. -/
def Late : Prop := ∀ (C : Setting) (x : C.In), wins C (fun _ => askAt x fun v => .ret ([], x, v.toList)) = 0 ∧
  wins C (fun _ => askAt x fun v => guessAt x (v.getD 0) (askAt x fun _ => .ret ([], x, []))) = 0 ∧
  wins C (fun _ => .ret ([], x, [])) = 0
/-- The term in the number of keys is needed: a list of all keys wins, also where no distinguisher has an advantage. -/
def AllKeys : Prop := (∀ (C : Setting) (x : C.In), wins C (fun _ => .ret (Finset.univ.toList, x, [])) = 1) ∧
  ∀ (X : Type) [Fintype X] [AddCommGroup X] xor one step D,
    prp (perfectOn X xor one step).world (perfectOn X xor one step).aes D = 0
/-- The counts of Budget and Meets see each kind of call. -/
def Counts : Prop := ∀ (C : Setting) (x : C.In) n, let stop : Plays C C.Word := .ret ([], x, [])
  ¬ C.Budget (fun pk => hashAt pk x fun _ => stop) 0 n n n ∧ ¬ C.Budget (fun _ => askAt x fun _ => stop) n 0 n n ∧
  ¬ C.Budget (fun _ => guessAt x 0 stop) n n 0 n ∧ ¬ C.Budget (fun _ => .ret ([], x, [0])) n n n 0 ∧
  C.Budget (fun pk => hashAt pk x fun _ => guessAt x 0 (askAt x fun _ => .ret ([], x, [0]))) 1 1 1 1 ∧
  ∀ q d h, ¬ C.Meets (fun _ => .ask (.inr (.output x)) fun _ => .ret True) q d h 0
/-- With no key the values are told from uniform ones. With a perfect cipher the two blocks of the key still differ, so the
term for forced collisions is needed. -/
def Told : Prop := ∀ n, (keyless n).sim.delta (keyless n).world (fun _ => unif _) (fun pk => .ask (.inl (.inr (pk, ()))) fun e =>
    .ask (.inr (.output ())) fun v => .ret (v = some (e.1 + e.2))) = 1 - 1 / 2 ^ (n + 1) ∧
  (perfect n).sim.delta (perfect n).world (fun _ => unif _) (fun pk => .ret (pk.2.1 = pk.2.2)) = 1 / 2 ^ (n + 1)

theorem pr_const {p : Prog C.Call C.Ans Prop} {c : ℝ≥0∞} (h : ∀ G, mean (fixed G p) ind = c) : C.world.Pr p = c.toReal := by
  refine congrArg ENNReal.toReal ((mean_ind_true _).symm.trans (le_antisymm ?_ ?_))
  · simpa [world] using transfer_one C.τ C.tab _ p ind (pure ()) (fun _ => 0) c fun ω g => by simp [h]
  · simpa [world] using transfer_one C.τ C.tab _ (pure ()) (fun _ => c) p ind 0 fun ω g => by simp [h]
theorem wins_eq {A : C.Sys.Player C.Word} {P : Prop}
    (h : ∀ G k s, ∀ u ∈ (C.play G A s (C.cipher G k)).support, (k ∈ u.1.1 ∨ C.Hit G s (C.cipher G k) u) ↔ P) :
    wins C A = (ind P).toReal := pr_const fun G => by
  rw [fixed_lists, mean_bind, ← mean_const (unif (C.K × C.Seed)) (ind P)]
  exact mean_congr _ fun z _ => (mean_map _ _ _).trans ((mean_congr _ fun u hu => ind_congr (h G z.1 z.2 u hu)).trans (mean_const _ _))
theorem fresh_nil (x : C.In) : System.Fresh (S := C.Sys) [] x := ⟨fun ⟨_, _, e⟩ => e, by simp⟩
theorem keyless_wins : Keyless := fun n => by
  refine ⟨(wins_eq (P := True) fun G k s u hu => iff_true_intro ?_).trans (by simp [ind_pos]),
    (wins_eq (P := True) fun G k s u hu => iff_true_intro ?_).trans (by simp [ind_pos])⟩
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu
    exact .inr (.inl ⟨fresh_nil _, List.mem_singleton.2 rfl⟩)
  · simp only [play, hashAt, guessAt, askAt, Prog.via, strip, call, Prog.pure_eq, Prog.bind, Tape.run_ask] at hu
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu
    exact .inr (.inr ⟨(), _, [], List.suffix_cons _ _, fresh_nil _, List.mem_cons_self⟩)
theorem late : Late := fun C x => by
  refine ⟨(wins_eq (P := False) fun G k s u hu => iff_false_intro ?_).trans (by simp [ind_neg]),
    (wins_eq (P := False) fun G k s u hu => iff_false_intro ?_).trans (by simp [ind_neg]),
    (wins_eq (P := False) fun G k s u hu => iff_false_intro ?_).trans (by simp [ind_neg])⟩
  all_goals
    simp only [play, guessAt, askAt, Prog.via, strip, call, Prog.bind, Tape.run_ask] at hu
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu
    rintro (h | ⟨fr, h⟩ | ⟨y, v, l, sf, fr, -⟩)
  · simp at h
  · exact fr.2 _ List.mem_cons_self
  · simp [List.suffix_cons_iff] at sf
  · simp at h
  · simp at h
  · simp only [List.suffix_cons_iff, List.cons.injEq, List.suffix_nil, reduceCtorEq, or_false] at sf
    rcases sf with e | ⟨e, rfl⟩ | e
    · cases e.1
    · cases e; exact fr.2 _ List.mem_cons_self
    · cases e.1
  · simp at h
  · simp at h
  · simp at sf
theorem allKeys : AllKeys := ⟨fun C x => (wins_eq (P := True) fun G k s u hu => iff_true_intro (by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu
    exact .inl (Finset.mem_toList.2 (Finset.mem_univ _)))).trans (by simp [ind_pos]), fun _ _ _ _ _ _ _ => sub_self _⟩
theorem counts : Counts := fun C x n => by
  have pk : C.PK := (Classical.arbitrary _, 0, 0)
  refine ⟨fun B => absurd (B.hash pk).1 (by simp [hashes]), fun B => absurd (B.ask pk).1 (by simp [requests]),
    fun B => absurd (B.guess pk).1 (by simp [guesses]), fun B => absurd (B.list pk) (by simp [Leaves]),
    ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ _ _ _ => le_rfl⟩, fun q d h M => absurd (M.ask pk).1 (by simp [requests])⟩
  all_goals simp [hashAt, guessAt, askAt, Law.Calls, hashes, requests, guesses]
theorem told : Told := fun n => by
  have real {C : Setting} (A : C.values.Player Prop) (P : Prop)
      (h : ∀ G k s, fixed (gives G (s, C.keyOf G s (C.cipher G k)) (C.cipher G k)) ((A (s, C.keyOf G s (C.cipher G k))).via (strip G)) =
        .pure P) : C.values.real C.world A = (ind P).toReal := pr_const fun G => by
    rw [fixed_bare]
    simp only [fixed_real, fixed_teller, h, mean_bind, mean_pure, mean_const]
  have c : ((Fintype.card (Bits n) : ℝ≥0∞)⁻¹).toReal = 1 / 2 ^ (n + 1) := by simp
  have l : (1 : ℝ) / 2 ^ (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ one_le_two
  constructor
  · rw [System.Sim.delta, real _ True fun G k s => ?_,
      pr_const (c := (Fintype.card (Bits n) : ℝ≥0∞)⁻¹) fun G => ?_, c, ind_pos trivial, ENNReal.toReal_one, abs_of_nonneg (by linarith)]
    swap; · exact congrArg PMF.pure (eq_true rfl)
    rw [fixed_sim, mean_bind, ← mean_const (unif (keyless n).PK) (_⁻¹)]
    refine mean_congr _ fun pk _ => (mean_map _ _ _).trans ((mean_bind _ _ _).trans ((mean_map _ _ _).trans ?_))
    refine Eq.trans (mean_congr _ fun v _ => (mean_pure _ _).trans ?_)
      ((mean_ind_eq _ ((G (.inr (pk, ()))).1 + (G (.inr (pk, ()))).2)).trans (unif_apply _))
    exact ind_congr Option.some_inj
  · rw [System.Sim.delta, real _ False fun G k s => ?_,
      pr_const (c := (Fintype.card (Bits n) : ℝ≥0∞)⁻¹) fun G => ?_, c, ind_neg id, ENNReal.toReal_zero, zero_sub, abs_neg,
      abs_of_nonneg (by positivity)]
    · rw [fixed_sim, mean_bind, mean_unif_prod, ← mean_const (unif (perfect n).Seed) (_⁻¹)]
      refine mean_congr _ fun s _ => ?_
      rw [mean_unif_prod, mean_comm, ← mean_const (unif (perfect n).X) (_⁻¹)]
      exact mean_congr _ fun b _ => (mean_congr _ fun a _ => (mean_map _ _ _).trans (mean_pure _ _)).trans
        ((mean_ind_eq _ _).trans (unif_apply _))
    · exact congrArg PMF.pure (eq_false fun e => (perfect n).step (by simpa using k.injective e))
end Vrf.Symmetric.AesSum.Witness
