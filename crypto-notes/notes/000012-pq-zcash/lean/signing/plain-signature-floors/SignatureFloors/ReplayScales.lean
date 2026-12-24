-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.LengthSchedule
/-! For adaptive verifiers, a run with a short signature is good at some scale. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors

section iid
variable {α : Type} [Fintype α] (L : Law α)
lemma Law.iid_acc (G : List α → ℝ) (n : ℕ) (acc : List α) : L.iid n acc G = L.iid n [] fun l => G (l ++ acc) := by
  induction n generalizing G with
  | zero => rfl
  | succ n ih => rw [Law.iid_succ, Law.iid_succ, ih]; rfl

/-- k of u independent draws, in all ways -/
lemma Law.iid_sublists : ∀ (u k : ℕ) (G : List α → ℝ), (∀ l, 0 ≤ G l) →
    (L.iid u [] fun l => ((l.sublistsLen k).map G).sum) ≤ u ^ k * L.iid k [] G
  | u, 0, G, _ => by simp [Law.iid]
  | 0, k + 1, G, _ => by simp [Law.iid]
  | u + 1, k + 1, G, h => by
      have a := Law.iid_sublists u (k + 1) G h
      have b := Law.iid_sublists u k (fun l => L.E fun x => G (x :: l)) fun l => L.E_nonneg fun _ => h _
      have c : 0 ≤ L.iid (k + 1) [] G := by simpa using L.iid_mono (G := fun _ => 0) _ _ h
      have d : ∀ ls : List (List α), (L.E fun x => (ls.map fun l => G (x :: l)).sum)
          = (ls.map fun l => L.E fun x => G (x :: l)).sum := fun ls => by
        induction ls with
        | nil => simp
        | cons l ls ih => simp only [List.map_cons, List.sum_cons, Law.E_add, ih]
      have e : (u : ℝ) ^ (k + 1) + u ^ k ≤ (u + 1) ^ (k + 1) := by
        have : (u : ℝ) ^ k ≤ (u + 1) ^ k := by gcongr; linarith
        rw [pow_succ, pow_succ]; nlinarith [Nat.cast_nonneg (α := ℝ) u]
      rw [← Law.iid_succ] at b
      rw [Law.iid_succ]
      simp only [List.sublistsLen_succ_cons, List.map_append, List.sum_append, List.map_map, Law.E_add,
        Law.E_const, Function.comp_def, d, Law.iid_add]
      push_cast; nlinarith
end iid

variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

lemma HL_E (t : ℕ) (G : R0 → (X → Y) → List (M × R) → ℝ) :
    ((sc.HL t).E fun z => G z.1 z.2.1 (List.ofFn z.2.2)) = sc.EW fun r f => sc.rho.iid t [] (G r f) := by
  simp only [HL, Law.E_prod, EW, ← ls_ofFn sc.rho sc.rho id (fun _ => rfl) t id Function.injective_id]
  rfl

lemma short_agree {r r' : R0} {f f' : X → Y} {l l' : List (M × R)} (e : sc.short r f l = sc.short r' f' l')
    {x : X} (hx : x ∈ (sc.short r f l).cells) : f x = f' x := by
  have a : ∀ r f l y, some (x, y) ∈ ((sc.short r f l).2.1 :: (sc.short r f l).2.2).flatten → y = f x := by
    intro r f l y hy
    have b : ∀ c, some (x, y) ∈ sc.mask (sc.pk r f) f c → y = f x := fun c hc => by
      obtain ⟨z, -, h⟩ := List.mem_map.1 hc
      split_ifs at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); rfl
    obtain ⟨T, h1, h2⟩ := List.mem_flatten.1 hy
    rcases List.mem_cons.1 h1 with rfl | h1
    · exact b _ h2
    · obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 h1; exact b _ h2
  obtain ⟨_ | ⟨z, y⟩, h1, h2⟩ := List.mem_map.1 (mem_cellsOf.1 hx)
  · simp at h2
  obtain rfl : z = x := by simpa using h2
  exact (a _ _ _ y h1).symm.trans (a _ _ _ y (e ▸ h1))

/-- The short history does not depend on the other cells that Ver can read. -/
lemma short_off {r : R0} {f g : X → Y} {l : List (M × R)}
    (h : ∀ x, x ∉ sc.RR (sc.pk r f) ∨ x ∈ (sc.short r f l).cells → g x = f x) :
    sc.short r g l = sc.short r f l ∧ sc.sk r g = sc.sk r f := by
  have a : ∀ x, (x ∈ (sc.Gen r).calls f ∨ ∃ ρ ∈ l, x ∈ (sc.tryT (sc.sk r f) (sc.pk r f) ρ).calls f) → g x = f x :=
    fun x hx => h x (or_iff_not_imp_left.2 fun e => sc.mem_short.2 ⟨not_not.1 e, hx⟩)
  exact ⟨sc.short_congr (fun x hx => a x (Or.inl hx)) fun ρ hρ x hx => a x (Or.inr ⟨ρ, hρ, hx⟩),
    congrArg Prod.fst ((sc.Gen r).congr fun x hx => a x (Or.inl hx)).1⟩

variable (m : M) (s : S)
def leaf (h : Hist X Y PK) (f : X → Y) : Finset X := ((sc.Ver h.1 m s).calls f).toFinset
variable {m s} in
lemma leaf_congr {h : Hist X Y PK} {f g : X → Y} (e : ∀ x ∈ sc.leaf m s h f, g x = f x) :
    sc.leaf m s h g = sc.leaf m s h f := by
  rw [leaf, (Q.congr _ fun x hx => e x (List.mem_toFinset.2 hx)).2, leaf]

/-- Given the short history and the verifier's leaf, further runs behave as a replay. -/
lemma replay_bound (t k : ℕ) (ms : List (Option X)) (Φ : Hist X Y PK → (X → Y) → ℝ) (Φ0 : ∀ h f, 0 ≤ Φ h f)
    (hΦ : ∀ h f g, (∀ x ∈ sc.leaf m s h f, g x = f x) → Φ h g = Φ h f) :
    ((sc.HL t).E fun z => Φ (sc.shortZ z) z.2.1 * sc.rho.iid k [] fun l => ind (ms = marks (sc.shortZ z).cells
      (sc.leaf m s (sc.shortZ z) z.2.1) (steps (l.map (sc.runReads (sc.sk z.1 z.2.1) (sc.shortZ z).1 z.2.1))) ms.length))
    ≤ (sc.HL t).E fun z => Φ (sc.shortZ z) z.2.1 * (ind (cellsOf ms ⊆ sc.leaf m s (sc.shortZ z) z.2.1) *
      sc.replay t k (sc.shortZ z) z.2.1 ms) := by
  refine Law.E_mono_cls _ sc.shortZ fun z0 => ?_
  set h := sc.shortZ z0 with hh
  let gg : (X → Y) → X → Y := ov h.cells z0.2.1
  let Dm : (X → Y) → Finset X := fun g => sc.leaf m s h (gg g) \ h.cells
  have RRl : ∀ g, ∀ x ∈ sc.leaf m s h g, x ∈ sc.RR h.1 := fun g x hx =>
    mem_filter.2 ⟨mem_univ _, _, _, _, List.mem_toFinset.1 hx⟩
  have off : ∀ g r (f f' : X → Y) l, (∀ x ∉ Dm g, f' x = f x) → sc.short r f l = h →
      sc.short r f' l = h ∧ sc.sk r f' = sc.sk r f := fun g r f f' l e1 e2 => e2 ▸ sc.short_off fun x hx =>
    e1 x fun c => hx.elim (fun d => d (by
      rw [show sc.pk r f = h.1 from congrArg Prod.fst e2]; exact RRl _ x (mem_sdiff.1 c).1))
      fun d => (mem_sdiff.1 c).2 (e2 ▸ d)
  have swap : ∀ K : R0 × (X → Y) × (Fin t → M × R) → ℝ, ((sc.HL t).E fun z => K z * ind (sc.shortZ z = h))
      = (Law.pi sc.μ).E fun g => (sc.HL t).E fun z =>
        K (z.1, ov (Dm g) g z.2.1, z.2.2) * ind (sc.shortZ z = h) := fun K => by
    simp only [HL, Law.E_prod]
    rw [Law.E_comm (Law.pi sc.μ)]
    congr 1; funext r
    rw [pi_stop sc.μ Dm fun g g' e => by
      simp only [Dm]
      rw [sc.leaf_congr (f := gg g) fun x hx => by
        simp only [gg, ov]; split_ifs with c
        exacts [rfl, e x (mem_sdiff.2 ⟨hx, c⟩)]]]
    congr 1; funext g; congr 1; funext f; congr 1; funext c
    congr 2
    exact propext ⟨fun e => (off g r _ _ _ (fun x hx => (if_neg hx).symm) e).1,
      fun e => (off g r _ _ _ (fun x hx => if_neg hx) e).1⟩
  have ag : ∀ g (z : R0 × (X → Y) × (Fin t → M × R)), sc.shortZ z = h →
      ∀ x ∈ sc.leaf m s h (gg g), ov (Dm g) g z.2.1 x = gg g x := fun g z e x hx => by
    by_cases c : x ∈ h.cells
    · simp only [gg, ov, if_pos c, if_neg fun d : x ∈ Dm g => (mem_sdiff.1 d).2 c]
      exact sc.short_agree e (by rw [show sc.short z.1 z.2.1 _ = h from e]; exact c)
    · simp only [gg, ov, if_neg c]; exact if_pos (mem_sdiff.2 ⟨hx, c⟩)
  rw [swap, swap]
  refine Law.E_mono _ fun g => ?_
  have R := (sc.HL t).rat_mul_eq sc.shortZ h (h2 := fun _ => 1) (C := 1) (h1 := fun z => sc.rho.iid k [] fun l =>
    ind (Match h.cells (steps (l.map (sc.runReads (sc.sk z.1 z.2.1) h.1 (ov (cellsOf ms.tail) (gg g) z.2.1)))) ms))
    (fun _ => sc.iid_nonneg fun _ => ind_nonneg _) fun z => by
      simpa using sc.rho.iid_mono (H := fun _ => 1) k [] fun _ => ind_le_one _
  have R' := congrArg (Φ h (gg g) * ind (cellsOf ms ⊆ sc.leaf m s h (gg g)) * ·) R
  simp only [← Law.E_mul] at R'
  refine le_trans (Law.E_mono _ fun z => ?_) (R'.ge.trans (Law.E_mono _ fun z => ?_))
  all_goals
    by_cases e : sc.shortZ z = h
    swap
    · simp [ind_neg e]
    obtain ⟨e1, e2⟩ := off g z.1 z.2.1 (ov (Dm g) g z.2.1) _ (fun x hx => if_neg hx) e
    have e3 := sc.leaf_congr (ag g z e)
    rw [ind_pos e]
    simp only [shortZ, e1, e2, e3, hΦ _ _ _ (ag g z e), mul_one, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Φ0 _ _)
  · rw [← Law.iid_mul]
    refine Law.iid_mono _ _ _ fun l => ?_
    rw [← ind_and']
    refine ind_mono fun H => ⟨fun x hx => (mem_marks.1 (H ▸ mem_cellsOf.1 hx)).1, ?_⟩
    refine sc.match_oracle _ _ _ (f := ov (Dm g) g z.2.1) (fun x hx => ?_) (by rw [H]; exact marks_match ..)
    by_cases c : x ∈ cellsOf ms.tail
    · have := (mem_marks.1 (H ▸ List.mem_of_mem_tail (mem_cellsOf.1 c))).1
      rw [ag g z e x this]; exact if_pos c
    · refine (if_neg c).trans (if_neg fun d => ?_).symm
      refine hx.elim (fun b => b (RRl _ x (mem_sdiff.1 d).1)) fun b => c (mem_cellsOf.2 ?_)
      rcases ms with _ | ⟨o, ms⟩
      · simp at b
      · rw [List.tail_cons, (List.cons.inj H).2]
        exact mem_marks.2 ⟨(mem_sdiff.1 d).1, (mem_sdiff.1 d).2, b⟩
  · by_cases c : cellsOf ms ⊆ sc.leaf m s h (gg g)
    · rw [sc.replay_congr t k h fun x hx => ag g z e x (c (mem_cellsOf.2 (List.mem_of_mem_tail hx)))]; rfl
    · simp [ind_neg c]

variable (t0 R' k L : ℕ) (e : ℝ)
/-- at each of the scales below j, some k runs read cells of A in an unlikely way -/
def OddCh (f : X → Y) (A : Finset X) : ℕ → Hist X Y PK → Prop
  | 0, _ => True
  | j + 1, h => sc.Odd (t0 * (1 + R') ^ j) (t0 * (1 + R') ^ j * R') k L e h f A ∧
      OddCh f A j (h.drop (t0 * (1 + R') ^ j * R'))
lemma OddCh_congr {f g : X → Y} {A : Finset X} (hA : ∀ x ∈ A, g x = f x) :
    ∀ j h, sc.OddCh t0 R' k L e g A j h ↔ sc.OddCh t0 R' k L e f A j h
  | 0, _ => Iff.rfl
  | j + 1, _ => and_congr (sc.Odd_congr _ _ _ _ _ hA) (OddCh_congr hA j _)

lemma short_append (r : R0) (f : X → Y) (l' l : List (M × R)) :
    (sc.short r f (l' ++ l)).drop l'.length = sc.short r f l ∧ (sc.short r f (l' ++ l)).2.2.take l'.length
      = l'.map (sc.runReads (sc.sk r f) (sc.pk r f) f) := by
  simp [short, Hist.drop]

def oddW (w : ℝ) (j : ℕ) (h : Hist X Y PK) (f : X → Y) : ℝ :=
  ind (sc.OddCh t0 R' k L e f (sc.leaf m s h f) j h) * w ^ (sc.leaf m s h f ∩ h.cells).card

lemma odd_chain {q T : ℕ} (hq : 1 ≤ q) (hL : 1 ≤ L) (he : 0 ≤ e) (hA : ∀ h f, (sc.leaf m s h f).card ≤ q) :
    ∀ j : ℕ, t0 * (1 + R') ^ j ≤ T → (sc.EW fun r f => sc.rho.iid (t0 * (1 + R') ^ j) [] fun l =>
      sc.oddW m s t0 R' k L e (1 / (q * L ^ 2)) j (sc.short r f l) f) ≤ (T ^ k * (e * (3 * (L + 1)))) ^ j := by
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set w : ℝ := 1 / (q * L ^ 2) with hw
  have w0 : 0 < w := by positivity
  have w1 : w ≤ 1 := (div_le_one (by positivity)).2 (one_le_mul_of_one_le_of_one_le q1 (one_le_pow₀ L1))
  have W0 : ∀ j h f, 0 ≤ sc.oddW m s t0 R' k L e w j h f := fun _ _ _ => mul_nonneg (ind_nonneg _) (by positivity)
  intro j
  induction j with
  | zero =>
    refine fun _ => Law.E_le _ fun r => Law.E_le _ fun f => ?_
    rw [← sc.rho.iid_const (_ ^ 0) _ []]
    exact Law.iid_mono _ _ _ fun l => mul_le_one₀ (ind_le_one _) (by positivity) (pow_le_one₀ w0.le w1)
  | succ j ih =>
    intro hT
    set t := t0 * (1 + R') ^ j with ht
    have et : t0 * (1 + R') ^ (j + 1) = t + t * R' := by rw [ht]; ring
    let Φ : List (Option X) → Hist X Y PK → (X → Y) → ℝ := fun ms h f => sc.oddW m s t0 R' k L e w j h f *
      (w ^ ms.countP Option.isSome * ind (cellsOf ms ⊆ sc.leaf m s h f ∧ sc.rwt t k L h f ms < e))
    have Φ0 : ∀ ms h f, 0 ≤ Φ ms h f := fun _ _ _ => mul_nonneg (W0 ..) (mul_nonneg (by positivity) (ind_nonneg _))
    calc _ ≤ ∑ ms ∈ lsts univ L, (T : ℝ) ^ k * sc.EW fun r f => sc.rho.iid t [] fun l0 => Φ ms (sc.short r f l0) f *
          sc.rho.iid k [] fun l => ind (ms = marks (sc.short r f l0).cells (sc.leaf m s (sc.short r f l0) f)
            (steps (l.map (sc.runReads (sc.sk r f) (sc.short r f l0).1 f))) ms.length) := by
          simp only [EW, ← Law.E_mul, ← Law.E_sum, ← Law.iid_mul _ (_ ^ k), ← Law.iid_sum]
          refine Law.E_mono _ fun r => Law.E_mono _ fun f => ?_
          rw [et, Law.iid_add_len]
          refine Law.iid_mono _ _ _ fun l0 => ?_
          refine le_trans ?_ (sum_le_sum fun ms _ => ((mul_le_mul_of_nonneg_left ((sc.rho.iid_sublists (t * R') k _
            fun _ => ind_nonneg _).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
              (Nat.cast_le.2 (show t * R' ≤ T by omega)) k) (sc.iid_nonneg fun _ => ind_nonneg _))) (Φ0 ms _ _)).trans_eq (mul_left_comm ..)))
          simp only [← Law.iid_mul, ← Law.iid_sum]
          rw [Law.iid_acc]
          refine Law.iid_mono' _ _ _ fun l' hl => ?_
          rw [List.append_nil]
          have nn : ∀ ms ∈ lsts (univ : Finset (Option X)) L, 0 ≤ Φ ms (sc.short r f l0) f *
              ((l'.sublistsLen k).map fun l => ind (ms = marks (sc.short r f l0).cells (sc.leaf m s (sc.short r f l0) f)
              (steps (l.map (sc.runReads (sc.sk r f) (sc.short r f l0).1 f))) ms.length)).sum := fun ms _ =>
            mul_nonneg (Φ0 ..) (List.sum_nonneg fun a ha => by
              obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha; exact ind_nonneg _)
          by_cases H : sc.OddCh t0 R' k L e f (sc.leaf m s (sc.short r f (l' ++ l0)) f) (j + 1) (sc.short r f (l' ++ l0))
          swap
          · rw [oddW, ind_neg H, zero_mul]; exact sum_nonneg nn
          rw [oddW, ind_pos H, one_mul]
          obtain ⟨s1, s2⟩ := sc.short_append r f l' l0
          obtain ⟨⟨ts, a1, a2, n, a3, a4⟩, a5⟩ := H
          have cs := fun x => cells_split (h := sc.short r f (l' ++ l0)) l'.length (x := x)
          rw [← ht, ← hl, s2] at a1
          rw [← ht, ← hl, s1] at a4 a5
          simp only [s1, s2] at cs
          obtain ⟨l, b1, rfl⟩ := List.sublist_map_iff.1 a1
          change sc.rwt t k L _ f (marks _ (sc.leaf m s (sc.short r f l0) f) _ n) < e at a4
          change sc.OddCh t0 R' k L e f (sc.leaf m s (sc.short r f l0) f) j _ at a5
          change w ^ (sc.leaf m s (sc.short r f l0) f ∩ _).card ≤ _
          have cnt := marks_count (sc.short r f l0).cells (sc.leaf m s (sc.short r f l0) f)
            (steps (l.map (sc.runReads (sc.sk r f) (sc.pk r f) f))) n
          set ms := marks (sc.short r f l0).cells (sc.leaf m s (sc.short r f l0) f)
            (steps (l.map (sc.runReads (sc.sk r f) (sc.pk r f) f))) n with hms
          have ml : ms.length = n := marks_len ..
          refine le_trans ?_ (single_le_sum nn (a := ms) (mem_lsts.2 ⟨ml.le.trans a3, fun _ _ => mem_univ _⟩))
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (List.single_le_sum (x := 1) (fun a ha => by
              obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha; exact ind_nonneg _)  (List.mem_map.2 ⟨l,
            List.mem_sublistsLen.2 ⟨b1, by simpa using a2⟩, ind_pos (by rw [ml]; exact hms)⟩)) (Φ0 ..))
          simp only [Φ, oddW]
          rw [ind_pos a5, ind_pos ⟨fun x hx => (mem_marks.1 (mem_cellsOf.1 hx)).1, a4⟩, mul_one, mul_one, one_mul,
            ← pow_add]
          refine pow_le_pow_of_le_one w0.le w1 ((Nat.add_le_add_left cnt _).trans ?_)
          rw [← card_union_of_disjoint (disjoint_left.2 fun x a b =>
            (mem_marks.1 (mem_cellsOf.1 b)).2.1 (mem_inter.1 a).2)]
          refine card_le_card (union_subset (fun x a => mem_inter.2 ⟨(mem_inter.1 a).1,
            (cs x).2 (Or.inr (mem_inter.1 a).2)⟩) fun x a => ?_)
          obtain ⟨c1, -, c2⟩ := mem_marks.1 (mem_cellsOf.1 a)
          exact mem_inter.2 ⟨c1, (cs x).2 (Or.inl ((steps_sub a1).subset (List.mem_of_mem_take c2)))⟩
      _ ≤ ∑ ms ∈ lsts univ L, (T : ℝ) ^ k * (sc.HL t).E fun z => sc.oddW m s t0 R' k L e w j (sc.shortZ z) z.2.1 *
          (e * ((w * L) ^ ms.countP Option.isSome * ind (cellsOf ms ⊆ sc.leaf m s (sc.shortZ z) z.2.1))) := by
          refine sum_le_sum fun ms _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← HL_E]
          refine (sc.replay_bound m s t k ms (Φ ms) (Φ0 ms) fun h f g a => ?_).trans (Law.E_mono _ fun z => ?_)
          · simp only [Φ, oddW, sc.leaf_congr a, sc.OddCh_congr t0 R' k L e a]
            by_cases c : cellsOf ms ⊆ sc.leaf m s h f
            · rw [rwt, sc.replay_congr t k h fun x hx => a x (c (mem_cellsOf.2 (List.mem_of_mem_tail hx))), rwt]
            · simp only [c, false_and]
          · simp only [Φ, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (W0 ..)
            by_cases c : cellsOf ms ⊆ sc.leaf m s (sc.shortZ z) z.2.1 ∧ sc.rwt t k L (sc.shortZ z) z.2.1 ms < e
            · have := c.2.le
              rw [rwt, one_div_pow, one_div_mul_eq_div, div_le_iff₀ (by positivity)] at this
              rw [ind_pos c, ind_pos c.1, one_mul, one_mul, mul_one, mul_pow, mul_left_comm]
              gcongr
            · rw [ind_neg c, zero_mul, mul_zero]
              exact mul_nonneg he (mul_nonneg (by positivity) (ind_nonneg _))
      _ ≤ (T : ℝ) ^ k * (e * (3 * (L + 1)) * (sc.HL t).E fun z => sc.oddW m s t0 R' k L e w j (sc.shortZ z) z.2.1) := by
          rw [← mul_sum, ← Law.E_sum, ← Law.E_mul _ (e * _)]
          refine mul_le_mul_of_nonneg_left (Law.E_mono _ fun z => ?_) (by positivity)
          rw [← mul_sum, ← mul_sum, mul_comm]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ he) (W0 ..)
          have c := hA (sc.shortZ z) z.2.1
          generalize sc.leaf m s (sc.shortZ z) z.2.1 = A at c
          refine (sum_lsts univ _ (fun _ => mul_nonneg (by positivity) (ind_nonneg _)) (c := 1 + 1 / L)
            (le_add_of_nonneg_right (by positivity)) (fun l => ?_) L).trans ?_
          · have e1 : cellsOf (none :: l) = cellsOf l := by ext x; simp [mem_cellsOf]
            have e2 : ∀ y, cellsOf (some y :: l) = insert y (cellsOf l) := fun y => by ext x; simp [mem_cellsOf]
            simp only [Fintype.sum_option, e1, e2, List.countP_cons, Option.isSome_none, Option.isSome_some,
              Bool.false_eq_true, if_false, if_true, add_zero, insert_subset_iff, ind_and', ← mul_sum, ← sum_mul,
              sum_ind_mem, add_mul, one_mul, pow_succ]
            refine add_le_add le_rfl ?_
            have : w * L * A.card ≤ 1 / L := by
              calc _ ≤ w * L * q := by gcongr
                _ = _ := by rw [hw]; field_simp
            refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right this
              (mul_nonneg (by positivity) (ind_nonneg _)))
          · have := pow_inv_le (L := L) (a := 1 / L) (by positivity) le_rfl
            simp only [List.countP_nil, pow_zero, one_mul]
            rw [mul_comm 3]
            exact (mul_le_of_le_one_right (by positivity) (ind_le_one _)).trans (by gcongr)
      _ ≤ _ := by
          rw [pow_succ', mul_assoc (_ ^ k)]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (ih (by omega)))
            (by positivity)) (by positivity)
          exact sc.HL_E t fun r f l => sc.oddW m s t0 R' k L e w j (sc.short r f l) f

def oddA (j : ℕ) (r : R0) (f : X → Y) : ℝ :=
  sc.rho.iid (t0 * (1 + R') ^ j) [] fun l => sc.rho.E fun ρ =>
    ind (sc.Acc r f ρ f ∧ sc.OddCh t0 R' k L e f (sc.V r f ρ f) j (sc.short r f l))

lemma oddA_mean [Fintype S] {Q0 qS v q : ℕ} (hb : sc.Bounds Q0 qS v) (hv : v ≤ q) (hq : 1 ≤ q) (hL : 1 ≤ L)
    (he : 0 ≤ e) (J : ℕ) : sc.EW (sc.oddA t0 R' k L e J) ≤ Fintype.card S * ((q * L ^ 2) ^ v *
      ((t0 * (1 + R') ^ J : ℕ) ^ k * (e * (3 * (L + 1)))) ^ J) := by
  have q1 : (1 : ℝ) ≤ q * L ^ 2 := by exact_mod_cast Nat.mul_pos hq (by positivity)
  have hA : ∀ m s h f, (sc.leaf m s h f).card ≤ v := fun m s h f =>
    (List.toFinset_card_le _).trans ((hb.ver _ _ _).len f)
  calc _ ≤ sc.rho.E fun ρ => ∑ s : S, ((q : ℝ) * L ^ 2) ^ v * sc.EW fun r f => sc.rho.iid (t0 * (1 + R') ^ J) [] fun l =>
        sc.oddW ρ.1 s t0 R' k L e (1 / (q * L ^ 2)) J (sc.short r f l) f := by
        simp only [EW, ← Law.E_mul, ← Law.iid_mul, ← Law.E_sum, ← Law.iid_sum]
        rw [Law.E_comm sc.rho]
        refine Law.E_mono _ fun r => ?_
        rw [Law.E_comm sc.rho]
        refine Law.E_mono _ fun f => ?_
        rw [← Law.iid_comm]
        refine Law.iid_mono _ _ _ fun l => Law.E_mono _ fun ρ => ?_
        refine le_trans ?_ (single_le_sum (fun s _ => mul_nonneg (by positivity)
          (mul_nonneg (ind_nonneg _) (by positivity))) (mem_univ ((sc.Sign (sc.sk r f) ρ.1 ρ.2).run f)))
        rw [mul_left_comm]
        refine (ind_mono And.right).trans (le_mul_of_one_le_right (ind_nonneg _) ?_)
        rw [one_div_pow, mul_one_div, one_le_div (by positivity)]
        exact pow_le_pow_right₀ q1 ((card_le_card inter_subset_left).trans (hA ..))
    _ ≤ _ := Law.E_le _ fun ρ => (sum_le_card_nsmul _ _ _ fun s _ => mul_le_mul_of_nonneg_left
        (sc.odd_chain ρ.1 s t0 R' k L e hq hL he (fun h f => (hA _ _ h f).trans hv) J le_rfl)
        (by positivity)).trans_eq (by simp)

/-- Pr[good | w], with a base of t + u runs -/
def oddG (t u : ℕ) (r : R0) (f : X → Y) : ℝ :=
  sc.rho.iid (t + u) [] fun l => sc.rho.E fun ρ => ind (sc.Acc r f ρ f ∧
    Disjoint (sc.V r f ρ f ∩ sc.U r f l) ((sc.short r f l).drop u).cells ∧
    ¬ sc.Odd t u k L e (sc.short r f l) f (sc.V r f ρ f))

lemma odd_bridge (pa : Par) (had : pa.ad) (hu : pa.u ≤ pa.t) :
    sc.gam pa = sc.EW (sc.oddG pa.k (pa.k * pa.q) pa.el (pa.t - pa.u) pa.u) := by
  rw [gam, Ef, PO_E]
  congr 1; funext r; congr 1; funext f
  rw [oddG, Nat.sub_add_cancel hu, ← ls_ofFn sc.rho (sc.cellLaw pa.k pa.v) Prod.fst (fun g => by simp [cell_E])
    pa.t (fun i => (.inl i : pa.Idx)) Sum.inl_injective]
  simp only [good, W, ls_U0, had, if_true]; rfl

lemma odd_world {Q0 qS v : ℕ} (hb : sc.Bounds Q0 qS v) (hQ : Q0 ≤ t0) (hR : 0 < R') (r : R0) (f : X → Y) :
    ∀ J : ℕ, (sc.rho.E fun ρ => ind (sc.Acc r f ρ f)) ≤ sc.oddA t0 R' k L e J r f
      + ∑ j ∈ range J, sc.oddG k L e (t0 * (1 + R') ^ j) (t0 * (1 + R') ^ j * R') r f
      + J * ((qS + 1) / R')
  | 0 => by simp [oddA, OddCh]
  | j + 1 => by
      have ih := odd_world hb hQ hR r f j
      have key : sc.oddA t0 R' k L e j r f ≤ sc.oddA t0 R' k L e (j + 1) r f
          + sc.oddG k L e (t0 * (1 + R') ^ j) (t0 * (1 + R') ^ j * R') r f + (qS + 1) / R' := by
        unfold oddA oddG
        set t := t0 * (1 + R') ^ j with ht
        rw [show t0 * (1 + R') ^ (j + 1) = t + t * R' by rw [ht]; ring, Law.iid_add_len, Law.iid_add_len,
          ← sc.rho.iid_const (((qS : ℝ) + 1) / R') t [], ← Law.iid_add, ← Law.iid_add]
        refine Law.iid_mono' _ _ _ fun l hl => ?_
        rw [List.append_nil]
        refine le_trans ?_ (add_le_add le_rfl ((sc.ls_miss hb r f l (t * R')).trans
          (by rw [hl]; exact ls_rate (hQ.trans (Nat.le_mul_of_pos_right _ (by positivity))) hR)))
        rw [← Law.iid_add, ← Law.iid_add, ← sc.rho.iid_const (sc.rho.E _) (t * R') l]
        refine Law.iid_mono' _ _ _ fun l' hl' => ?_
        rw [← Law.E_add, ← Law.E_add]
        refine Law.E_mono _ fun ρ => three_cases fun a b c => ⟨a.1, ?_⟩
        have s1 := (sc.short_append r f l' l).1
        rw [hl'] at s1
        simp only [OddCh, ← ht, s1, a.2, and_true]
        refine not_not.1 fun d => b ⟨a.1, disjoint_left.2 fun x x1 x2 => ?_, d⟩
        obtain ⟨x3, x4⟩ := mem_inter.1 x1
        refine (mem_sdiff.1 x4).2 (c (mem_inter.2 ⟨x3, mem_sdiff.2
          ⟨?_, fun y => (mem_sdiff.1 x4).2 (sc.Seen_sub r f l l' y)⟩⟩))
        rw [s1, mem_short] at x2
        simp only [D, mem_union, List.mem_toFinset, ls_lst, ls_seen, V, verT]
        simp only [tryT_calls, List.mem_append] at x2
        rcases x2.2 with y | ⟨ρ, y1, y | y⟩
        exacts [Or.inl (Or.inl y), Or.inl (Or.inr ⟨ρ, y1, y⟩), Or.inr ⟨ρ, y1, y⟩]
      rw [sum_range_succ]; push_cast; linarith
end Scheme
end PlainSigFloors
