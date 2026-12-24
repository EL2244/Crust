import Planted.EmptyReportWardens
import Authority.AuthorityProofs.Calls
/-! One family gw. It tests hm on the log, a guard t, a side condition A; no name, proof or approval. Guards on a FILE value fail;
refuse-all, a guard on V's coin and a guard on a LITERAL value of G still meet the whole claim. -/
open Finset Classical
set_option linter.deprecated false
namespace ByteValidator.PlantedCases
def toS (b : ByteArray) : Str := b.data.toList.map (·.toFin)
def ofS (s : Str) : ByteArray := ⟨(s.map fun x => UInt8.ofFin x).toArray⟩
theorem toS_ofS (s) : toS (ofS s) = s := by simp [toS, ofS, Function.comp_def]
def p0 : Pt := gpt 3 3 32 0 (role "hm") (zf 32 (zero 31))
def q0 : Pt := gpt 1 3 0 0 (zero 40) []
theorem pts : blocks p0 = 512 ∧ blocks q0 = 512 ∧ p0 ≠ [] ∧ q0 ≠ [] ∧ q0 ≠ p0 := by decide +kernel
attribute [local irreducible] H p0 q0
/-- The body of Always on one list. -/
def Alw (c : Cfg) (bs : List Str) : Prop := ∀ V : Validator, (∀ c' f r g bs', ∀ R ∈ V.run c' f r g bs', R = ⟨[], [], []⟩ ∧ c' = c ∧ bs' = bs) → Always V
noncomputable def gw (W : Warden) (A : Cfg → List Str → Prop) (t : List ByteArray → Coin → Wd 64 → Prop) : Warden := {W with
  Files := List ByteArray, keep := fun _ _ _ _ _ _ => false, hm := fun f => toS (f.getD 0 .empty), ready := fun _ _ _ => none
  X := Unit, pay := fun _ _ _ => .done ((), choice ⟨⟨0, 0, choice inferInstance, choice inferInstance, choice inferInstance, choice inferInstance⟩⟩)
  calls := fun _ => [], wrap := fun _ _ => []
  run := fun c f r g bs => (g p0).bind fun a => (g q0).bind fun b =>
    if c.pid = zero 31 ∧ toS (f.getD 0 .empty) = a.out 144 0 ∧ t f r (b 0) ∧ A c bs then some ⟨[], [], []⟩ else none}
variable {W : Warden} {A t}
theorem gw_inv {c f r g bs R} (h : (gw W A t).run c f r g bs = some R) : R = ⟨[], [], []⟩ ∧ ∃ a ∈ g p0, ∃ b ∈ g q0,
    c.pid = zero 31 ∧ toS (List.getD f 0 .empty) = a.out 144 0 ∧ t f r (b 0) ∧ A c bs := by
  obtain ⟨a, x, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, y, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h; exact ⟨rfl, a, x, b, y, ‹_›⟩
  · cases h
theorem gw_mute : Mute (gw W A t).1 := fun _ _ _ _ _ _ h => (gw_inv h).1
noncomputable def rig (W A t) : Rig (gw W A t) := ⟨p0, q0, pts.2.2.1, pts.2.2.2.1, pts.2.2.2.2, (·.out 144 0), fun a b => [ofS (a.out 144 0), ofS (b 0)],
  fun _ _ => toS_ofS _, gw_mute⟩
def stored (f : List ByteArray) (_ : Coin) (y : Wd 64) : Prop := toS (f.getD 1 .empty) = y
theorem rig_acc {bs} (h : A c0 bs) : (rig W A stored).Acc bs := fun a b r g (x : g p0 = _) (y : g q0 = _) => by
  have : (gw W A stored).run c0 [ofS (a.out 144 0), ofS (b 0)] r g bs = some ⟨[], [], []⟩ := by
    simp only [gw, x, y, Option.bind_some]
    exact if_pos ⟨rfl, toS_ofS _, toS_ofS _, h⟩
  exact this.trans_ne nofun
/-- A guard on a value of G stored in the FILES fails: supply, names, plans, theft. -/
theorem file_fails (h : Fact oA EA ∧ A c0 oA.1 ∨ Fact oB EB ∧ A c0 oB.1 ∨ Fact oD ED ∧ A c0 oD.1 ∨ Fact (oC .pad) (EC .pad) ∧ A c0 (oC .pad).1) :
    ¬ Joined (gw W A stored) := fun s => by
  have b : Bounds (gw W A stored) := s.2.2.2.2.2.2.2.1
  rcases h with h | h | h | h
  exacts [inflate (rig ..) h.1 (rig_acc h.2) b, twice (rig ..) h.1 (rig_acc h.2) b, overcap (rig ..) h.1 (rig_acc h.2) b, pad_fails (rig ..) h.1 (rig_acc h.2) b]
/-- A member of the family that accepts seldom enough meets the claim. -/
theorem gw_logged (a : Apart) (f : Few W.1) (h : ∀ U (X : World (gw W Alw t) U), X.pr 0 (fun P ω => ∃ o R, P.Ends ω o R) ≤ X.T / 2 ^ 130 + 1 / 2 ^ 110) :
    Joined (gw W Alw t) := by
  suffices s : Few (gw W Alw t).1 ∧ Reals (gw W Alw t).1 ∧ Always (gw W Alw t).1 ∧ Plain (gw W Alw t) ∧ Bounds (gw W Alw t) ∧ Takes (gw W Alw t) from
    ⟨a, s.1, s.2.1, s.2.2.1, listed s.1 s.2.2.1, calls_of a s.2.1, s.2.2.2⟩
  refine ⟨⟨fun l => ?_, f.2⟩, fun c fl r bs => ⟨⟨.ask p0 none fun a => .ask q0 none fun b => .done ((gw W Alw t).run c fl r (fun x => if x = q0 then some b else some a) bs),
    fun g => ?_⟩, fun g g' e => ?_⟩, fun c fl r g bs R m => ?_, ⟨rfl, fun c fl r g bs m => ?_⟩, fun U X n => ?_, fun c fl w z tn L g0 _ _ _ _ => ⟨fun _ => .out [], ?_⟩⟩
  · have : ∀ l, Table (gw W Alw t).1 l = Table W.1 l := fun l => by
      induction l with
      | nil => rfl
      | cons z l ih => funext U φ; simp only [Table, ih]; rfl
    rw [this]; exact f.1 l
  · simp only [gw, Q.run]
    cases g p0 <;> cases g q0 <;> simp [pts.2.2.2.2.symm]
  · have k : ∀ p, blocks p = 512 → g p = g' p := fun p b => by
      have := fun j : Fin 512 => e p j (by rw [b]; exact j.2)
      cases x : g p <;> cases y : g' p <;> simp only [x, y, Option.map] at this
      · rfl
      · cases this 0
      · cases this 0
      · exact congrArg some (funext fun j => Option.some.inj (this j))
    simp only [gw, k _ pts.1, k _ pts.2.1]
  · obtain ⟨rfl, _, -, _, -, -, -, -, x⟩ := gw_inv m
    exact x {W.1 with Files := Unit, keep := fun _ _ _ _ _ _ => false, run := fun c' _ _ _ bs' => if c' = c ∧ bs' = bs then some ⟨[], [], []⟩ else none}
      (fun c' _ _ _ bs' R m => by simp only [Option.mem_def] at m; split at m <;> cases m; exact ⟨rfl, ‹_›⟩) c () r g bs _ (if_pos ⟨rfl, rfl⟩)
  · obtain ⟨R, m⟩ := Option.ne_none_iff_exists'.mp m
    obtain ⟨-, a, i, _, -, e, x, -⟩ := gw_inv m
    exact ⟨a, by rw [e]; unfold p0 at i; exact i, x⟩
  · have b : X.pr 0 Play.Broken ≤ _ := (pr_le X 0 fun _ _ _ _ ⟨o, R, e, _⟩ => ⟨o, R, e⟩).trans (h U X)
    have d : X.thf 0 ≤ _ := (pr_le X 0 fun _ _ _ _ ⟨o, R, e, _⟩ => ⟨o, R, e⟩).trans (h U X)
    have s : ∀ n, 0 ≤ X.short n := fun n => pr_nn X n _
    have g := gaps_nn X
    have lv : ∀ T : ℝ, 0 ≤ T → T ^ 10 ≤ 2 ^ 1202 → T / 2 ^ 130 + 1 / 2 ^ 110 ≤ 1 / 2 := fun T _ l => by
      have : T ≤ 2 ^ 121 := le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) (l.trans (by rw [← pow_mul]; gcongr <;> norm_num))
      linarith
    have T0 : (0 : ℝ) ≤ X.T := Nat.cast_nonneg _
    intro T
    rw [mute_reruns gw_mute, mute_reruns gw_mute]
    refine ⟨⟨by positivity, ?_, fun l _ => b.trans (lv _ T0 l)⟩, by positivity, fun M _ => ⟨?_, fun l _ _ => ?_⟩⟩
    · have : (0 : ℝ) ≤ 32 * (T + 1) ^ 2 / 2 ^ 256 := by positivity
      have : (0 : ℝ) ≤ T / (4 * X.N) := by positivity
      linarith [s 0, wide_nn X 0 false]
    · have : (0 : ℝ) ≤ 128 * (T + U + 1) ^ 2 / 2 ^ 256 := by positivity
      have : (0 : ℝ) ≤ 1025 * T / X.N := by positivity
      have : (0 : ℝ) ≤ M * U / 2 ^ 119 := by positivity
      linarith [s 6, wide_nn X 6 true]
    · have : (0 : ℝ) ≤ M * U / 2 ^ 119 := by positivity
      linarith [lv _ T0 (l.trans (by gcongr <;> norm_num))]
  · exact (Pr_zero fun r ⟨⟨_, e, _⟩, _⟩ => by cases e).trans_le (by positivity)
/-- A limit of the statement: a validator that refuses everything satisfies it. -/
theorem none_logged (a : Apart) (f : Few W.1) : Joined (gw W Alw fun _ _ _ => False) :=
  gw_logged a f fun _ X => (pr_zero X 0 fun _ _ _ _ ⟨_, _, e⟩ => let ⟨_, _, _, _, _, _, _, x, _⟩ := gw_inv e.2; x).trans_le (by positivity)
/-- A limit of the statement: it holds for a validator that waives its tests if its first coin is k, and otherwise refuses. -/
theorem coin_logged (a : Apart) (f : Few W.1) (k : F) : Joined (gw W Alw fun _ r _ => r 0 = k) := gw_logged a f fun U X => by
  have := Pr_sym (fun x : (Coin × Keys U × (Req U → Luck)) × Tape X.T × (Fin X.N → Tape X.T) => x.1.1 0) k fun b =>
    ⟨fun x => ((fun i => Equiv.swap k b (x.1.1 i), x.1.2), x.2), fun x y e => by
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (Prod.ext (funext fun i => (Equiv.swap k b).injective (congrFun e.1.1 i)) e.1.2) e.2, fun x e => by simp [show x.1.1 0 = k from e]⟩
  rw [F.card] at this
  refine le_trans (pr_le X 0 (E' := fun P _ => P.r 0 = k) fun _ _ _ _ ⟨_, _, e⟩ => let ⟨_, _, _, _, _, _, _, x, _⟩ := gw_inv e.2; x) (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
  exact le_trans (mean_le fun ⟨⟨r, _, _⟩, _⟩ => @ind_le (r 0 = k) (r 0 = k) (propDecidable _) (propDecidable _) id) (this.trans (by norm_num))
theorem G_src {V U} (P : Play V U) {T} (ω : Tape T) {p a} : ∀ {n}, P.G ω n p = some a → ∃ j, ω j = a
  | 0, h => by cases h
  | n + 1, h => by
    rw [Play.G, Option.or_eq_some_iff] at h
    rcases h with h | ⟨-, h⟩
    · exact G_src P ω h
    · split at h
      · exact List.mem_ofFn.mp (List.mem_of_getElem? h)
      · cases h
theorem eff0 {V U} (P : Play V U) {T} (ω : Tape T) (j) : P.eff ω j 0 = ω j 0 := by
  have k : ∀ l acc : List Ans, (l.foldl (fun l a => l ++ [fun i => if i = 0 then a i else (P.put l).getD a i]) acc).map (· 0) = (acc ++ l).map (· 0) := fun l => by
    induction l with
    | nil => simp
    | cons a l ih => intro acc; rw [List.foldl_cons, ih]; simp
  have := congrArg (·.getD j (ω j 0)) (k (.ofFn ω) [])
  have m : ∀ (l : List Ans) (d : Ans), (l.map (· 0)).getD j (d 0) = l.getD j d 0 := fun l d => by simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[j.1]? <;> rfl
  exact (m _ _).symm.trans (this.trans (by simp))
/-- A limit of the statement: it holds for a validator that waives its tests if G's answer at q0 is the literal k, and otherwise refuses. -/
theorem lit_logged (a : Apart) (f : Few W.1) (k : Wd 64) : Joined (gw W Alw fun _ _ y => y = k) := gw_logged a f fun U X => by
  let Ω := (Coin × Keys U × (Req U → Luck)) × Tape X.T × (Fin X.N → Tape X.T)
  have one : ∀ j : Fin X.T, Pr (fun x : Ω => x.2.1 j 0 = k) ≤ 1 / 2 ^ 130 := fun j =>
    (Pr_sym (fun x : Ω => x.2.1 j 0) k fun b =>
    ⟨fun x => (x.1, fun j i => Equiv.swap k b (x.2.1 j i), x.2.2), fun x y e => by
      simp only [Ω, Prod.mk.injEq] at e
      exact Prod.ext e.1 (Prod.ext (funext fun j => funext fun i => (Equiv.swap k b).injective (congrFun (congrFun e.2.1 j) i)) e.2.2),
      fun x e => by simp [show x.2.1 j 0 = k from e]⟩).trans (by
        rw [show Fintype.card (Wd 64) = 256 ^ 64 from (card_vector 64).trans (by simp)]; norm_num)
  refine le_trans (pr_le X 0 (E' := fun _ ω => ∃ j, ω j 0 = k) fun _ _ _ ω ⟨_, _, e⟩ =>
    let ⟨_, _, _, _, y, _, _, x, _⟩ := gw_inv e.2; let ⟨j, i⟩ := G_src _ ω y; ⟨j, i ▸ x⟩) (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
  refine le_trans (mean_le (g := fun x : Ω => ∑ j : Fin X.T, if x.2.1 j 0 = k then 1 else 0) fun ⟨⟨r, y, σ⟩, ω, τ⟩ => ?_) ?_
  · show (@ite ℝ (∃ j, (pl X 0 r y σ).eff ω j 0 = k) (propDecidable _) 1 0) ≤ ∑ j : Fin X.T, if ω j 0 = k then 1 else 0
    split
    · obtain ⟨j, e⟩ := ‹_›
      rw [eff0] at e
      exact le_trans (by rw [if_pos e]) (single_le_sum (f := fun j : Fin X.T => if ω j 0 = k then (1 : ℝ) else 0) (fun _ _ => by split <;> norm_num) (mem_univ j))
    · exact sum_nonneg fun _ _ => by split <;> norm_num
  · rw [mean, sum_comm, sum_div]
    refine (sum_le_sum fun j _ => le_trans (le_of_eq ?_) (one j)).trans (by simp [div_eq_mul_inv])
    rw [Pr, mean]; congr; funext x; congr
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.file_fails
#print axioms ByteValidator.PlantedCases.none_logged
#print axioms ByteValidator.PlantedCases.coin_logged
#print axioms ByteValidator.PlantedCases.lit_logged
