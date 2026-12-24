import Vrf.Symmetric.Sharp.Proof.Gap
import Vrf.Symmetric.ManyIdeal.Proof.Games
/-! # The gap for many owners -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Symmetric.Sharp
open Quantum (Tabled)
open Classical Common Vrf.Core Function Fintype Vrf.Symmetric.Ideal Vole Qrom
open Vrf.Symmetric.Ideal.Many (pool Pks Sec Pre pts seen)
open scoped ENNReal
/-- New entries at m points, one after another. -/
theorem start {X : Type} [Fintype X] [Nonempty X] {c : ℝ≥0∞} : ∀ {m : ℕ} (z : Fin m → X) (L : List (X × X)) (I : (Fin m → X) → ℝ≥0∞)
    (R : (Fin m → X) → Equiv.Perm X → ℝ≥0∞), (∀ v, I v ≤ 1) → (¬ (Injective z ∧ ∀ i, ∀ x ∈ L, x.1 ≠ z i) → ∀ v, I v = 0) →
    (∀ v L', L'.length = L.length + m → (∀ e, e ∈ L' ↔ e ∈ L ∨ ∃ i, e = (z i, v i)) → wt L' * I v ≤ upon L' (R v) + wt L' * c) →
    wt L * mean (unif _) I ≤ (upon L fun P => R (P ∘ z) P) + wt L * (c + m * (L.length + m) / card X)
  | 0, z, L, I, R, _, _, h => by
    have e (v : Fin 0 → X) : v = Fin.elim0 := Subsingleton.elim ..
    have := h Fin.elim0 L rfl (by simp)
    rw [show I = fun _ => I Fin.elim0 from funext fun v => congrArg I (e v), mean_const, Nat.cast_zero, zero_mul, ENNReal.zero_div, add_zero]
    exact this.trans_eq (congrArg (· + _) (upon_congr fun P _ => congrArg (R · P) (e _).symm))
  | m + 1, z, L, I, R, le, zero, h => by
    by_cases ok : Injective z ∧ ∀ i, ∀ x ∈ L, x.1 ≠ z i
    swap; · rw [funext (zero ok), mean_const, mul_zero]; exact zero_le
    rw [show mean (unif _) I = mean (unif X) fun w => mean (unif (Fin m → X)) fun v => I (Fin.cons w v) by
      rw [← mean_unif_congr (Fin.consEquiv fun _ => X), mean_unif_prod]; rfl]
    refine (fresh (fun w => (z 0, w)) (· (z 0)) (fun _ _ => Iff.rfl) ((mean_mono _ fun w _ => ind_mono ?_).trans (old_le L (·.2)))
      (fun w => mean_le _ fun _ _ => le _) (c := c + m * ((L.length + 1 : ℕ) + m) / card X) (R := fun w P => R (Fin.cons w (P ∘ Fin.tail z)) P) fun w =>
      start (Fin.tail z) ((z 0, w) :: L) _ (fun v => R (Fin.cons w v)) (fun _ => le _) (fun n => (n ⟨ok.1.comp (Fin.succ_injective _),
        fun i => List.forall_mem_cons.2 ⟨fun e => Fin.succ_ne_zero i (ok.1 e).symm, ok.2 _⟩⟩).elim) fun v L' a b => h _ L' (by simp [a]; omega)
        fun e => by simp [b, Fin.exists_fin_succ, Fin.tail, or_comm, or_assoc, or_left_comm]).trans (add_le_add (le_of_eq ?_) ?_)
    · simp only [New, not_forall, not_and_or, not_not]
      rintro ⟨y, hy, q | q⟩
      exacts [absurd q (ok.2 0 y hy), ⟨y, hy, q⟩]
    · exact upon_congr fun P _ => congrArg (R · P) (funext fun i => by cases i using Fin.cases <;> rfl)
    · rw [add_assoc, ← ENNReal.add_div]; gcongr; norm_cast; nlinarith
namespace Many
variable {Z G K α : Type} {V : Z → Type} {RG : G → Type} {M : Mode V RG K} {m : ℕ} {Act Peek : Type} {Ans : Act → Type} {Seen : Peek → Type}
  {ν : (z : Z) → PMF (V z)} {E : Env G RG} (ans : (a : Act) → Ans a) (see : Option (Sec M m) → (p : Peek) → Seen p)
  (B : Pks M m → Prog _ (Ideal.Rep (pool M m) Ans Seen) α)
abbrev Out (M : Mode V RG K) (m : ℕ) (α : Type) (Ans : Act → Type) (Seen : Peek → Type) := ((α × Held (pool M m) Peek) × St (pool M m) Ans Seen) × Pre M m
def masked (ω : List M.X) (pk : Pks M m) := (B pk).serve (mask (M := pool M m)) ([], ω, [])
def between (n : ℕ) (W : List M.X → Pks M m → Sec M m → Out M m α Ans Seen → Prop) : Prog (Z ⊕ G) (Two V RG) Prop :=
  sample (draws M.X n) >>= fun ω => Many.keyless ans see (masked B ω) (W ω)
theorem fixed_between (ok : M.Ok ν) (g n W) : fixed g (between ans see B n W) True = mean (unif _) fun pk => mean (unif _) fun k =>
    mean (unif _) fun P => mean (draws M.X n) fun ω => mean (blind (M := pool M m) ans (see none) g (pts pk) P (B pk) ([], ω, []) ([], [])) fun z =>
      ind (W ω pk k (z, seen g fun i => (pk i).1)) := by
  rw [between, ← mean_ind_true, mean_fixed_sample]
  simp only [mean_ind_true, Many.fixed_keyless ans see ok]
  rw [mean_comm]; refine congrArg _ (funext fun pk => ?_)
  rw [mean_comm]; refine congrArg _ (funext fun k => ?_)
  rw [mean_comm]; rfl
def base (pk : Pks M m) (y : Pre M m) (k : Sec M m) : List (M.X × M.X) := List.ofFn fun i => (y.1 i + M.inn (k i), y.2 i (pk i).2 (k i))
abbrev Touched (pk : Pks M m) (k : Sec M m) (r : Out M m α Ans Seen) : Prop :=
  Touch (M := pool M m) (see (some k)) (see none) (base pk r.2 k) (some fun x => k x.1) r.1.1.2 r.1.2.1
variable {B} {r : ℕ} (hr : ∀ pk, Law.Calls (fun x => onP (M := pool M m) x || req x) (B pk) r) (W : α → Sec M m → Log (pool M m) Ans Seen → Prop)
include hr
theorem real_ge (ok : M.Ok ν) (hE : Whole E) (e : M.R ≃ M.X) : (beside (.random ν) E).Pr (between ans see B r fun _ pk k z =>
      W z.1.1.1 k z.1.2.2 ∧ ¬ Touched see pk k z) ≤ (M.world ν E).Pr (Many.real ans see B W) + (r * (m + r) / card M.X + m * ((0 : ℕ) + m) / card M.X) := by
  rw [Many.real_eq ans see e B ok hE]
  refine pr_le_add (tabled hE) (by positivity) fun g => ?_
  rw [fixed_between ans see B ok, ENNReal.ofReal_add (by positivity) (by positivity), ← cast_err, ← cast_err]
  simp only [← mean_ind_true (fixed ..), Many.whole, Many.game_eq, mean_fixed_sample, mean_fixed_map, if_true, pure_bind, _root_.map_bind,
    Many.fixed_pre ok, Functor.map_map, Many.mean_pairs]
  rw [← mean_add_const]
  refine mean_mono _ fun s _ => ?_
  rw [mean_comm, ← mean_add_const]
  refine mean_mono _ fun k _ => ?_
  rw [mean_comm]
  refine mean_le _ fun P₀ _ => ?_
  let T (i) := Equiv.ofBijective _ (ok.onto g (s i) (k i))
  let pk (v : Fin m → M.X) : Pks M m := fun i => (s i, (T i).symm (v i))
  let z (i) := (seen g s).1 i + M.inn (k i)
  have b (v) : base (pk v) (seen g s) k = List.ofFn fun i => (z i, v i) := congrArg _ (funext fun i => congrArg _ ((T i).apply_symm_apply _))
  have := start z [] (fun v => left' (M := pool M m) ans (see (some k)) (see none) (base (pk v) (seen g s) k) (some fun x => k x.1) g (pts (pk v)) P₀
      (fun a l => ind (W a k l)) (B (pk v)) r [] [] ([], []))
    (fun v => right' (M := pool M m) ans (see (some k)) (some fun x => k x.1) g (pts (pk v)) (fun a l => ind (W a k l)) (B (pk v)) ([], []))
    (fun _ => left_le (fun _ _ => ind_le_one _) ..) (fun n v => le_zero_iff.1 (mean_le _ fun ω _ => (left_zero (M := pool M m) (φ := fun a l => ind (W a k l)) (base := base (pk v) (seen g s) k) (ok := some fun x => k x.1) (s := ([], [])) (.inr (.inl fun nd => n ⟨by
      erw [b v] at nd; simpa [used, List.nodup_ofFn, comp_def] using nd, by simp⟩))).le))
    fun v L l i => claim (M := pool M m) (fun _ _ => ind_le_one _) _ r r m [] [] ([], []) L (hr _) le_rfl (by simp [l]) fun y => by erw [b v]; simp [i, used, List.mem_ofFn, eq_comm]
  rw [wt_nil, one_mul, one_mul, ← mean_unif_congr (Equiv.piCongrRight T)] at this
  simp only [left', ← ind_and, pk, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply, List.length_nil] at this
  refine this.trans (add_le_add_left ?_ _)
  rw [← mean_unif_congr (Equiv.funUnique Unit (Equiv.Perm M.X)).symm]
  refine mean_mono _ fun P _ => (mul_le_of_le_one_left' (ind_le_one _)).trans_eq ?_
  have : Many.named e s (fun i => Many.twist e ((seen g s).2 i) (k i) (P (z i))) = pk (P ∘ z) :=
    funext fun i => by
      have o : Bijective fun x => (seen g s).2 i x (k i) := ok.onto g (s i) (k i)
      rw [Many.named, Many.twist, dif_pos o]; exact congrArg (Prod.mk _) (e.symm_apply_apply _)
  exact (congrArg (fun p => mean (fixed g ((B p).serve (Many.below ans see p P (some k)) ([], []))) fun a => ind (W a.1 k a.2.2)) this).symm
theorem blank_ge (ok : M.Ok ν) (hE : Whole E) : (beside (.random ν) E).Pr (between ans see B r fun _ _ k z => W z.1.1.1 k z.1.2.2) ≤
    (beside (.random ν) E).Pr (Many.keyless ans see B fun _ k z => W z.1.1 k z.1.2.2) + r * ((0 : ℕ) + r) / card M.X := by
  refine pr_le_add (tabled hE) (by positivity) fun g => ?_
  rw [fixed_between ans see B ok, ← cast_err, Many.fixed_keyless ans see ok, ← mean_add_const]
  refine mean_mono _ fun pk _ => ?_
  rw [← mean_add_const]; refine mean_mono _ fun k _ => mean_le _ fun P₀ _ => ?_
  have := claim (M := pool M m) (ans := ans) (lit := see none) (dark := see none) (base := []) (ok := none) (g := g) (pt := pts pk) (P₀ := P₀)
    (φ := fun a l => ind (W a k l)) (fun _ _ => ind_le_one _) _ r r 0 [] [] ([], []) [] (hr pk) le_rfl le_rfl (by simp [used])
  rw [wt_nil, one_mul, one_mul] at this
  simp only [left', Touch, used, Option.elim_none, List.append_nil, List.not_mem_nil, false_and, exists_false, and_false, List.map_nil,
    List.nodup_nil, not_true, ne_eq, or_self, not_false_eq_true, ind_true, mul_one] at this
  exact this.trans (add_le_add_left (mean_mono _ fun P _ => mul_le_of_le_one_left' (ind_le_one _)) _)
omit hr
/-- The log of keyed calls. -/
abbrev book (e : M.R ≃ M.X) (pk : Pks M m) (z : Out M m α Ans Seen) := Many.firsts e z.2 (fun i => e (pk i).2) ++ z.1.2.1.map Many.logged
def Chosen (e : M.R ≃ M.X) (pk : Pks M m) (k : Sec M m) (z : Out M m α Ans Seen) : Prop :=
  (∃ x ∈ z.1.1.2.1, if x.1 then ∃ y ∈ book e pk z, Keyed.zin k y = ⟨(), x.2.1⟩ else ∃ y ∈ book e pk z, Keyed.yout k y = ⟨(), x.2.2⟩) ∨
    ∃ p ∈ z.1.1.2.2.2, see (some k) p ≠ see none p
theorem chosen_le {Q : ℕ} {ε η : ℝ} (hη : ∀ x, mass (unif _) {s | see (some s) x ≠ see none x} ≤ η) (e pk) (z : Out M m α Ans Seen) :
    mean (unif _) (fun k => ind (Chosen see e pk k z ∧ ¬ Keyed.Bad (unif _) Q ε k (book e pk z))) ≤
      (z.1.1.2.1.length + z.1.1.2.2.2.length : ℕ) * .ofReal (max ε η) := by
  by_cases h : (∀ a, Keyed.loadIn (unif _) (book e pk z) a ≤ ε) ∧ ∀ a, Keyed.loadOut (unif _) (book e pk z) a ≤ ε
  swap
  · refine mean_le _ fun k _ => (ind_neg fun u => h ⟨fun a => not_lt.1 fun c => u.2 (.inr (.inl ⟨a, c⟩)),
      fun a => not_lt.1 fun c => u.2 (.inr (.inr (.inl ⟨a, c⟩)))⟩).trans_le zero_le
  have cast {f a} (ha : (Keyed.load (unif (Sec M m)) f (book e pk z) a).toReal ≤ ε) : Keyed.load (unif _) f (book e pk z) a ≤ .ofReal (max ε η) :=
    (ENNReal.ofReal_toReal (Keyed.load_ne_top _ _ _ _)).ge.trans (ENNReal.ofReal_le_ofReal (ha.trans (le_max_left ..)))
  rw [Nat.cast_add, add_mul]
  refine (mean_mono _ fun _ _ => ind_mono And.left).trans ((mean_ind_or_le ..).trans (add_le_add ((mean_mono _ fun k _ => Modes.ind_list _ _).trans ?_)
    ((mean_mono _ fun k _ => Modes.ind_list _ _).trans ?_)))
  · rw [Modes.mean_list _ _ fun (x : Bool × M.X × M.X) k => ind (if x.1 then ∃ y ∈ book e pk z, Keyed.zin k y = ⟨(), x.2.1⟩
      else ∃ y ∈ book e pk z, Keyed.yout k y = ⟨(), x.2.2⟩)]
    refine Modes.list_le _ fun ⟨d, a, b⟩ _ => ?_
    cases d
    exacts [(Keyed.touch_le ..).trans (cast ((Keyed.load_toReal ..).trans_le (h.2 _))), (Keyed.touch_le ..).trans (cast ((Keyed.load_toReal ..).trans_le (h.1 _)))]
  · rw [Modes.mean_list _ _ fun p k => ind (see (some k) p ≠ see none p)]
    refine Modes.list_le _ fun p _ => ?_
    rw [mean_ind]
    exact (ENNReal.ofReal_toReal (by rw [← mean_ind]; exact mean_ind_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal ((hη p).trans (le_max_right ..)))
/-- A hashed point that some key sends to one of the blocks. -/
def Met (ω : List M.X) (pk : Pks M m) (k : Sec M m) (z : Out M m α Ans Seen) : Prop :=
  ∃ x ∈ Many.calls z.2.1 z.1.2.1, x.2 + M.inn (k x.1.own) ∈ 0 :: ω
theorem touch_cases (ok : M.Ok ν) {Q ε g} {e : M.R ≃ M.X} {pk : Pks M m} {k ω} {z} (hω : ∀ x ∈ z.1.2.1, x.1 = false → x.2.1 ∈ 0 :: ω) :
    let r : Out M m α Ans Seen := (z, seen g fun i => (pk i).1)
    Touched see pk k r → Keyed.Bad (unif _) Q ε k (book e pk r) ∨ Met ω pk k r ∨ Chosen see e pk k r := by
  intro r h
  have e₁ : (used (M := pool M m) (base pk r.2 k) (some fun x => k x.1) z.2.1).map (fun f => ((⟨(), f.1⟩, ⟨(), f.2⟩) : Sigma (One M) × Sigma (One M))) =
      (book e pk r).map fun y => (Keyed.zin k y, Keyed.yout k y) := by
    simp only [used, base, book, Many.firsts, Option.elim_some, List.map_append, List.map_ofFn, List.map_map]
    refine congrArg₂ _ (congrArg _ (funext fun i => congrArg (Prod.mk _) (congrArg _ ?_))) rfl
    show _ = (Many.twist e (r.2.2 i) (k i)).symm (e (pk i).2 - 0)
    rw [Many.twist_eq e (T := r.2.2 i) (ok.onto g (pk i).1 (k i)), sub_zero]; exact congrArg (fun y => r.2.2 i y (k i)) (e.symm_apply_apply _).symm
  have e₂ : (used (M := pool M m) (base pk r.2 k) (some fun x => k x.1) z.2.1).map (·.1) = (Many.calls r.2.1 z.2.1).map fun x => x.2 + M.inn (k x.1.own) := by
    simp only [used, base, Many.calls, Option.elim_some, List.map_append, List.map_ofFn, List.map_map]; rfl
  rcases h with ⟨x, hx, f, hf, q⟩ | h | h
  · have := List.mem_map_of_mem (f := fun f => ((⟨(), f.1⟩, ⟨(), f.2⟩) : Sigma (One M) × Sigma (One M))) hf
    rw [e₁] at this
    obtain ⟨y, hy, u⟩ := List.mem_map.1 this
    rcases q with q | q
    · cases d : x.1
      · have := List.mem_map_of_mem (f := (·.1)) hf
        rw [e₂] at this
        obtain ⟨c, hc, v⟩ := List.mem_map.1 this
        exact .inr (.inl ⟨c, hc, by rw [v, ← q]; exact hω x hx d⟩)
      · exact .inr (.inr (.inl ⟨x, hx, by rw [if_pos d]; exact ⟨y, hy, q ▸ congrArg Prod.fst u⟩⟩))
    · exact .inr (.inr (.inl ⟨x, hx, by rw [if_neg (by simp [q.1])]; exact ⟨y, hy, q.2 ▸ congrArg Prod.snd u⟩⟩))
  · refine .inl (.inr (.inr (.inr fun nd => h ?_)))
    have := congrArg (List.map Prod.fst) e₁
    rw [List.map_map, List.map_map] at this
    exact List.Nodup.of_map (fun a => (⟨(), a⟩ : Sigma (One M))) (by rw [List.map_map]; exact this ▸ nd)
  · exact .inr (.inr (.inr h))
/-- The key of the owner with the number j among those whose calls may use the point z. -/
def nth (pk : Pks M m) (k : Sec M m) (j : ℕ) (z : Z) : M.Key :=
  ((Finset.univ.filter fun i => ∃ x : Many.Name M m, x.own = i ∧ x.at pk = z).toList[j]?).elim 0 k
def moved (pk : Pks M m) (k : Sec M m) (j : ℕ) (l : List (Z × M.X)) : List (Z × M.X) := l.map fun x => (x.1, x.2 + M.inn (nth pk k j x.1))
theorem met_cases (ap : M.Apart) {ω pk k s} {z : Out M m α Ans Seen} (h : Met ω pk k z) (hs : ¬ Many.Seeds pk s) :
    ∃ j ∈ Finset.range s, Has (Drawn (M := M) ω 0) (moved pk k j (Many.points pk z.2.1 z.1.2.1)) := by
  obtain ⟨x, hx, u⟩ := h
  let O := Finset.univ.filter fun i => ∃ y : Many.Name M m, y.own = i ∧ y.at pk = x.1.at pk
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem (Finset.mem_toList.2 (show x.1.own ∈ O from Finset.mem_filter.2 ⟨Finset.mem_univ _, x.1, rfl, rfl⟩))
  have : O.card ≤ s := (Finset.card_le_card fun i hi => by
    obtain ⟨y, rfl, e⟩ := (Finset.mem_filter.1 hi).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Many.same_at ap e).1⟩).trans (not_lt.1 fun c => hs ⟨(pk x.1.own).1, c⟩)
  refine ⟨j, Finset.mem_range.2 (by rw [Finset.length_toList] at hj; omega), fun _ => (_, _), fun _ => List.mem_map_of_mem (List.mem_map_of_mem hx),
    fun _ _ _ => Subsingleton.elim .., ?_⟩
  show x.2 + M.inn (nth pk k j (x.1.at pk)) + M.inn 0 ∈ 0 :: ω
  rwa [map_zero, add_zero, nth, List.getElem?_eq_getElem hj, e]
variable [∀ z, Fintype (V z)]
theorem touch_le (hT : Select.Tuples) (ok : M.Ok ν) (ap : M.Apart) (hE : Whole E) {μ s t f n h u : ℕ} {ε η : ℝ} (hε : M.LoadAny μ s t f ε) (η0 : 0 ≤ η)
    (e : M.R ≃ M.X) (hη : ∀ x, mass (unif _) {s | see (some s) x ≠ see none x} ≤ η) (c : ∀ pk, Law.Calls (onP (M := pool M m)) (B pk) h)
    (c' : ∀ pk, Law.Calls (onH (M := pool M m)) (B pk) u) (hn : ∀ pk, Law.Calls (req (M := pool M m)) (B pk) n) :
    (beside (.random ν) E).Pr (between ans see B r fun _ pk k z => Touched see pk k z) ≤ h * max ε η + s * ((u + m + 1) * (r + 1) / card M.X) +
      ((n + m) * ε + (M.rare μ n (u + m + 1) + M.piles m s t + m * M.fat ν E f)) := by
  set E' := beside (.random ν) E
  have w : work ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) ((u + m + 1 : ℕ) : ℝ) = u + m + 1 := by simp [work]; exact Real.sq_sqrt (by positivity)
  have cnt (ω pk) : Counted (mark (M := pool M m)) (onH (M := pool M m)) 1 0 0 u (masked B ω pk) :=
    (Counted.classical (mask_calls (M := pool M m) _ (c' pk) _)).mono zero_le_one le_rfl le_rfl le_rfl
  have m0 : 0 ≤ max ε η := le_max_of_le_right η0
  let p₁ := between ans see B r fun _ => Many.Scarce μ s t f n ε
  let p₂ (j : Fin s) := between ans see B r fun ω pk k z => Has (Drawn (M := M) ω 0) (moved pk k j (Many.points pk z.2.1 z.1.2.1))
  let p₃ := between ans see B r fun _ pk k z => z.1.1.2.1.length + z.1.1.2.2.2.length ≤ h ∧ Chosen see e pk k z ∧ ¬ Keyed.Bad (unif _) (n + m) ε k (book e pk z)
  have a := Proof.pr_le_sum (E := E') (tabled hE) (between ans see B r fun _ pk k z => Touched see pk k z) (Sum.elim ![p₁, p₃] p₂) fun g => by
    simp only [sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, p₁, p₂, p₃, fixed_between ans see B ok, ← mean_sum, ← mean_add]
    refine mean_mono _ fun pk _ => mean_mono _ fun k _ => mean_mono _ fun P _ => mean_mono _ fun ω _ => mean_mono _ fun z hz => ?_
    have i := blind_keeps (M := pool M m) ans (see none) g (pts pk) P (fun u _ => (∀ x ∈ u.1, x.1 = false → x.2.1 ∈ 0 :: ω) ∧ u.2.1 ⊆ ω) (fun u _ d x i =>
      ⟨List.forall_mem_cons.2 ⟨fun e => by
        obtain rfl : d = false := e
        show u.2.1.headD 0 ∈ _
        cases q : u.2.1 with
        | nil => exact List.mem_cons_self
        | cons a l => exact .tail _ (i.2 (by rw [q]; exact List.mem_cons_self)), i.1⟩, fun _ m => i.2 (List.mem_of_mem_tail m)⟩) (fun _ _ _ i => i)
      (fun _ _ _ _ i => i) (B pk) ([], ω, []) ([], []) ⟨by simp, List.Subset.refl _⟩ z hz
    have len := ((mask_length (M := pool M m) (c pk) ([], ω, [])).served (under (M := pool M m) ans (see none) none (pts pk) P) ([], [])).fixed g z hz
    by_cases sc : Many.Scarce μ s t f n ε pk k (z, seen g fun i => (pk i).1)
    · exact (ind_le_one _).trans (le_add_right (le_add_right (ind_pos sc).ge))
    have nb := mt (Many.scarce_of_bad ok ap hε e g z) sc
    by_cases tc : Touched see pk k (z, seen g fun i => (pk i).1)
    swap; · exact (ind_neg tc).trans_le zero_le
    rcases (touch_cases see ok i.1 tc).resolve_left nb with q | q
    · obtain ⟨j, hj, q⟩ := met_cases ap q fun c => sc (.inr (.inr (.inr (.inl c))))
      exact (ind_le_one _).trans (le_add_left ((ind_pos q).ge.trans (Finset.single_le_sum (f := fun j : Fin s => ind (Has (Drawn (M := M) ω 0)
        (moved pk k j (Many.points pk (seen g fun i => (pk i).1).1 z.2.1)))) (fun _ _ => zero_le) (Finset.mem_univ ⟨j, Finset.mem_range.1 hj⟩))))
    · exact (ind_le_one _).trans (le_add_right (le_add_left (ind_pos ⟨by simpa using len, q, nb⟩).ge))
  simp only [sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val] at a
  have a₁ : E'.Pr p₁ ≤ (n + m) * ε + (M.rare μ n (u + m + 1) + M.piles m s t + m * M.fat ν E f) := by
    have this (ω) := Many.rare_le (B := masked B ω) ans see hT ok hE hε e (cnt ω) fun pk => mask_calls (M := pool M m) _ (hn pk) _
    rw [w] at this
    exact E'.pr_le_ofReal ((E'.pr_nonneg _).trans (this [])) ((law_sample_true ..).le.trans (mean_le _ fun ω _ =>
      (Env.ofReal_pr ..).ge.trans (ENNReal.ofReal_le_ofReal (this ω))))
  have a₂ (j) : E'.Pr (p₂ j) ≤ (u + m + 1) * (r + 1) / card M.X := by
    refine E'.pr_le_ofReal (by positivity) ((law_sample_true ..).le.trans (mean_le _ fun ω hω => (law_sample_true ..).le.trans
      (mean_le _ fun pk _ => (law_sample_true ..).le.trans (mean_le _ fun k _ =>
        (has_of (M := { M with block z v := M.block z v + M.inn (nth pk k j z) }) hT hE (Many.idle_counted ans see ok pk (cnt ω pk))
          (fun x => moved pk k j (Many.points pk x.2.1 x.1.2.1)) (M.seedAt (Classical.arbitrary _)) (fun x y hy => ?_)
          (fun g => Qrom.leaves_imp (fun x h y hy => ?_) (Many.idle_reads ans see pk g)) _ (drawn_mass (M := M) ω 0)).trans_eq ?_))))
    · obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
      have : M.counts y'.1 ∧ (ν y'.1).map (M.block y'.1) = unif M.X := by
        obtain ⟨⟨i | i, _⟩, -, rfl⟩ := List.mem_map.1 hy'
        exacts [ok.seeds _, ok.hashes _ _]
      exact ⟨this.1, (PMF.map_comp (M.block y'.1) _ (Equiv.addRight (M.inn (nth pk k j y'.1)))).symm.trans
        ((congrArg _ this.2).trans (unif_map_equiv _))⟩
    · obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
      exact congrArg (· + _) (h y' hy')
    · rw [add_comm m u, w, draws_length ω hω, pow_one, mul_div_assoc]
  have a₃ : E'.Pr p₃ ≤ h * max ε η := one_le (tabled hE) (by positivity) fun g => by
    rw [fixed_between ans see B ok, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    refine mean_le _ fun pk _ => ?_
    rw [mean_comm]; refine mean_le _ fun P _ => ?_
    rw [mean_comm]; refine mean_le _ fun ω _ => ?_
    rw [mean_comm]; refine mean_le _ fun z _ => ?_
    by_cases l : z.1.2.1.length + z.1.2.2.2.length ≤ h
    · exact (mean_mono _ fun _ _ => ind_mono And.right).trans ((chosen_le see hη e pk (z, _)).trans (by gcongr))
    · exact mean_le _ fun _ _ => (ind_neg fun u => l u.1).trans_le zero_le
  have := (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => a₂ j).trans_eq (by rw [Finset.sum_const, Finset.card_univ, card_fin, nsmul_eq_mul])
  linarith
/-- **The gap** between the real game and the game with no keys. -/
theorem gap (hT : Select.Tuples) (ok : M.Ok ν) (ap : M.Apart) (hE : Whole E) {μ s t f n h u : ℕ} {ε η : ℝ} (hε : M.LoadAny μ s t f ε) (η0 : 0 ≤ η)
    (hη : ∀ x, mass (unif _) {s | see (some s) x ≠ see none x} ≤ η) (c : ∀ pk, Law.Calls (onP (M := pool M m)) (B pk) h)
    (c' : ∀ pk, Law.Calls (onH (M := pool M m)) (B pk) u) (hn : ∀ pk, Law.Calls (req (M := pool M m)) (B pk) n) :
    |(M.world ν E).Pr (Many.real ans see B W) - (beside (.random ν) E).Pr (Many.keyless ans see B fun _ k r => W r.1.1 k r.1.2.2)| ≤
      h * max ε η + M.loaded h u n m * ε + M.meets h 0 (n + m) + (M.rare μ n (u + m + 1) + M.piles m s t + m * M.fat ν E f) := by
  let g : Table (Two V RG) := fun
    | .inl z => (ν z).support_nonempty.some | .inr x => (E.answer x E.start.support_nonempty.some).support_nonempty.some.1
  let e : M.R ≃ M.X := .ofBijective _ (ok.onto g (Classical.arbitrary _) 0)
  have hr (pk) := calls_or (c pk) (hn pk)
  let p₁ := (M.keyed.crowd m).keygen >>= fun y => (B y.1).serve (Many.honest ans see) (y.1, y.2, [])
  let p₂ := sample (unif _) >>= fun pk => sample (unif (Sec M m)) >>= fun k => (k, ·) <$> Many.idle ans see B pk
  let p₃ := sample (draws M.X (h + n)) >>= fun ω => sample (unif _) >>= fun pk => sample (unif (Sec M m)) >>= fun k =>
    (pk, k, ·) <$> Many.idle ans see (masked B ω) pk
  have e₁ (W) : Many.real ans see B W = (fun r => W r.1 r.2.2.1 r.2.2.2) <$> p₁ := by simp only [Many.real, p₁, _root_.map_bind]
  have e₂ (W : Sec M m → _ → Prop) : Many.keyless ans see B (fun _ => W) = (fun r => W r.1 r.2) <$> p₂ := by
    simp only [Many.keyless, p₂, _root_.map_bind, Functor.map_map]
  have e₃ (W : _ → Sec M m → _ → Prop) : between ans see B (h + n) (fun _ => W) = (fun r => W r.1 r.2.1 r.2.2) <$> p₃ := by
    simp only [between, Many.keyless, p₃, _root_.map_bind, Functor.map_map]
  have a := real_ge ans see hr W ok hE e; have a' := real_ge ans see hr (fun a k l => ¬ W a k l) ok hE e
  have b := blank_ge ans see hr W ok hE; have b' := blank_ge ans see hr (fun a k l => ¬ W a k l) ok hE
  have t := touch_le (r := h + n) ans see hT ok ap hE hε η0 e hη c c' hn
  simp only [e₁, e₂, e₃] at a a' b b' t ⊢
  have s₁ := (pr_split (M.world ν E) p₁ (fun r => W r.1 r.2.2.1 r.2.2.2) fun _ => True).1
  have s₂ := (pr_split (beside (.random ν) E) p₂ (fun r => W r.2.1.1 r.1 r.2.1.2.2) fun _ => True).1
  have s₃ := pr_split (beside (.random ν) E) p₃ (fun r => W r.2.2.1.1.1 r.2.1 r.2.2.1.2.2) fun r => Touched see r.1 r.2.1 r.2.2
  have s₄ := (pr_split (beside (.random ν) E) p₃ (fun r => ¬ W r.2.2.1.1.1 r.2.1 r.2.2.1.2.2) fun r => Touched see r.1 r.2.1 r.2.2).2
  have n₀ : ((h + n : ℕ) : ℝ) * (m + (h + n : ℕ)) / card M.X + m * ((0 : ℕ) + m) / card M.X + (h + n : ℕ) * ((0 : ℕ) + (h + n : ℕ)) / card M.X ≤
      M.meets h 0 (n + m) := by
    rw [Mode.meets, ← add_div, ← add_div]; gcongr; push_cast
    nlinarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h), (Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have n₁ : s * ((u + m + 1) * (((h + n : ℕ) : ℝ) + 1) / card M.X) + (n + m) * ε ≤ M.loaded h u n m * ε := by
    have N : (0 : ℝ) < card M.Key := by exact_mod_cast card_pos
    have : (s : ℝ) ≤ card M.Key * ε := by
      have := (div_le_iff₀' N).1 hε.2.1
      have : (1 : ℝ) ≤ μ := by exact_mod_cast hε.1
      nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
    rw [Mode.loaded, add_mul (n + m : ℝ), add_comm]
    refine add_le_add_right ((mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by push_cast; ring)) _
  rw [abs_le]; constructor <;> linarith [s₃.1, s₃.2]
end Many
end Vrf.Symmetric.Sharp
