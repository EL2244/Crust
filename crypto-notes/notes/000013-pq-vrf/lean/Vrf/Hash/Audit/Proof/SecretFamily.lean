import Vrf.Hash.Audit.Statement.Secrecy
import Vrf.Hash.Audit.Proof.Scheme
import Vrf.Hash.Secrecy.Main
/-! The values of audited keys meet the conditions of delayed programming. -/
noncomputable section
namespace Vrf.Hash.Audit.Secret
open Classical Common Quantum.Textbook Function Vrf.Core Vrf.Hash.Delay Vrf.Hash.Secrecy
variable {X Salt Msg T : Type} {k : Kind} {e : Pt k Salt Msg ↪ X} {pick : T → Salt × Half → Salt × Half} {σ : Node → Salt}
  {hashed : Bool} {n : ℕ}
local notation "F" => family e pick σ hashed n

theorem cut_self (y : Node) (h) : cut 32 y h = y := rfl
theorem ix_fin {c c' : Fin (2 ^ k.h)} (a : ix c = ix c') : c = c' :=
  Table.ix_fin ((h_le k).trans (by decide)) a
theorem two_le (k : Kind) : 2 * 2 ^ k.h ≤ 2 ^ 32 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by have := h_le k; omega)
theorem L_lt (k : Kind) : k.L < 2 ^ 32 := by cases k with | table => show 1 < _; decide | chains s => exact s.hL.2
theorem at_val {a : ℕ} (h : a < 2 * 2 ^ k.h) : at' k a = .narrow ⟨a, h⟩ := congrArg _ (Fin.ext (Nat.mod_eq_of_lt h))
theorem point_step (v : Name k → Node) (c) (j : Fin k.L) :
    point (Msg := Msg) σ v (.link c j.castSucc) = down (own v) c (v (.link c j.succ)) := dif_pos j.2
theorem point_top (v : Name k → Node) (c) : point (Msg := Msg) σ v (.link c (Fin.last _)) = .wide (.secret (v .seed) (ix c)) :=
  dif_neg (lt_irrefl _)
theorem ins_step (c) (j : Fin k.L) : ins (.link c j.castSucc : Name k) = {.own, .link c j.succ} := dif_pos j.2
theorem ins_top (c) : ins (.link c (Fin.last _) : Name k) = {.seed} := dif_neg (lt_irrefl _)
theorem known {S} (u : Fin n) : (F).Known S (u, .own) ∧ (F).Known S (u, .audit) ∧ (∀ c, (F).Known S (u, .link c 0)) ∧
    ∀ a, (F).Known S (u, .narrow a) :=
  ⟨.pub (.inl rfl), .pub (.inr (.inl rfl)), fun _ => .pub (.inr (.inr (.inl ⟨_, rfl⟩))), fun _ => .pub (.inr (.inr (.inr ⟨_, rfl⟩)))⟩
/-- The points that hold a value which may be unknown. -/
theorem closed {S a} (l : (F).Live a) (no : ¬ (F).Open S a) (v) :
    (∃ u, ¬ (F).Known S (u, .seed) ∧ ((F).point a v = e (.wide (.salt (v (u, .seed)))) ∨
      ∃ c, (F).point a v = e (.wide (.secret (v (u, .seed)) c)))) ∨
    ∃ u c, ∃ j : Fin k.L, ¬ (F).Known S (u, .link c j.succ) ∧ let w b := v (u, b)
      ((F).point a v = e (down (own w) c (w (.link c j.succ))) ∨
        ∃ r i m, (F).point a v = e (.wide (.output (own w, r) (ix c) i (shown w (c, j)) m))) := by
  rcases a with ⟨u, _ | _ | _ | ⟨c, j⟩ | a⟩ | ⟨u, t, p, m⟩
  · exact l.elim
  · exact .inl ⟨u, fun s => no (by rintro _ ⟨_, rfl, rfl⟩; exact s), .inl rfl⟩
  · exact (no (by rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩; exact (known u).2.2.1 c)).elim
  · induction j using Fin.lastCases with
    | last => exact .inl ⟨u, fun s => no (by rintro _ ⟨_, h, rfl⟩; rw [ins_top] at h; cases h; exact s), .inr ⟨_, congrArg e (point_top ..)⟩⟩
    | cast j => exact .inr ⟨u, c, j, fun s => no (by
        rintro _ ⟨_, h, rfl⟩; rw [ins_step] at h; rcases h with rfl | rfl; exacts [(known u).1, s]), .inl (congrArg e (point_step ..))⟩
  · refine (no ?_).elim
    rintro _ ⟨_, h, rfl⟩
    simp only [ins] at h; split at h
    · rcases h with rfl | rfl | rfl; exacts [(known u).2.1, (known u).2.2.2 _, (known u).2.2.2 _]
    · rcases h with rfl | rfl; exacts [(known u).2.1, (known u).2.2.1 _]
  · exact .inr ⟨u, p.1, p.2, fun s => no (by
      rintro _ ⟨_, rfl | rfl | rfl | rfl, rfl⟩; exacts [(known u).1, (known u).2.1, (known u).2.2.2 _, s]), .inr ⟨_, _, _, rfl⟩⟩
abbrev draws (ι : Type) [Fintype ι] : PMF (ι → Node) := unif _
instance : Nonempty (Pt k Salt Msg) := ⟨.heads 0⟩
theorem hidden {δ : ℝ} (H : k.Hides n δ) (S w x) : pr (draws (Fin n × Name k)) (fun u => let v := mix ((F).Known S) w u
    (F).good v ∧ ∃ a, (F).Live a ∧ ¬ (F).Open S a ∧ (F).point a v = x) ≤ δ := by
  have d : (n : ℝ) * (1 / 2 ^ 256) ≤ δ := by
    cases k with
    | table => obtain ⟨a, rfl⟩ := H; have : (n : ℝ) ≤ 2 ^ 128 := by exact_mod_cast a
               linarith
    | chains s =>
      refine le_trans ?_ H
      have : (1 : ℝ) ≤ 2 ^ s.h * s.L := by exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (by positivity) s.hL.1)
      rw [mul_one_div, mul_assoc]; gcongr; exact le_mul_of_one_le_right n.cast_nonneg this
  by_cases c : ∃ y, e (.wide (.salt y)) = x ∨ ∃ i, e (.wide (.secret y i)) = x
  · obtain ⟨y, c⟩ := c
    refine le_trans (pr_mono _ fun u ⟨_, a, l, no, p⟩ => ?_) ((pr_guess_of spread_node ((F).Known S) w
      (fun u : Fin n => (u, .seed)) y).trans (by rwa [Fintype.card_fin]))
    rcases closed l no _ with ⟨u, s, q | ⟨_, q⟩⟩ | ⟨u, c', j, -, q | ⟨_, _, _, q⟩⟩ <;> rw [q] at p <;>
      rcases c with rfl | ⟨i, rfl⟩ <;> replace p := e.injective p <;>
      first | (cases p; done) | (refine ⟨u, s, ?_⟩; injection p with p; injection p) | (cases k <;> cases p)
  cases k with
  | chains s hh =>
    let y : Pt (.chains s hh) Salt Msg → Node := fun | .wide (.step y) | .wide (.output _ _ _ y _) => y | _ => 0
    refine le_trans (pr_mono _ fun u ⟨_, a, l, no, p⟩ => ?_) ((pr_guess_of spread_node ((family e pick σ hashed n).Known S) w
      (fun a : Fin n × s.Pos => (a.1, .link a.2.1 a.2.2.succ)) (y (invFun e x))).trans
        (by simpa [div_eq_mul_inv, mul_assoc, Kind.Hides] using H))
    rcases closed l no _ with ⟨u, s, q | ⟨_, q⟩⟩ | ⟨u, c', j, s, q | ⟨_, _, _, q⟩⟩ <;> rw [q] at p
    exacts [(c ⟨_, .inl p⟩).elim, (c ⟨_, .inr ⟨_, p⟩⟩).elim, ⟨(u, c', j), s, by rw [← p, leftInverse_invFun e.injective]; rfl⟩,
      ⟨(u, c', j), s, by rw [← p, leftInverse_invFun e.injective]; rfl⟩]
  | table h hh =>
    obtain ⟨-, rfl⟩ := H
    have o (u') (z) : own (fun b => mix ((family e pick σ hashed n).Known S) w z (u', b)) = own fun b => w (u', b) := by
      simp only [own, mix_on (known u').1]
    by_cases d : ∃ (u : Fin n) (c : Fin (2 ^ h)) (y : Half), e (.wide (.leaf (own fun b => w (u, b)) (ix c) y)) = x ∨
        ∃ r j m, e (.wide (.output (own fun b => w (u, b), r) (ix c) j y m)) = x
    · obtain ⟨u₀, c₀, y, d⟩ := d
      refine le_trans (pr_mono _ fun z ⟨g, a, l, no, p⟩ => ?_) ((pr_guess_of spread_half ((family e pick σ hashed n).Known S) w
        (fun _ : Unit => (u₀, .link c₀ (Fin.succ 0))) y).trans (by simp))
      have i := g.2.1 (Nat.succ_ne_zero 15)
      simp only [o] at i
      rcases closed l no _ with ⟨u, s, q | ⟨_, q⟩⟩ | ⟨u, c', j, s, q | ⟨_, _, _, q⟩⟩ <;> rw [q] at p
      · exact (c ⟨_, .inl p⟩).elim
      · exact (c ⟨_, .inr ⟨_, p⟩⟩).elim
      · rcases d with rfl | ⟨_, _, _, rfl⟩ <;> replace p := Pt.wide.inj (e.injective p)
        · obtain ⟨a, b, f⟩ := Point.leaf.inj p
          rw [o] at a; obtain rfl := i a; obtain rfl := ix_fin b; obtain rfl : j = 0 := Subsingleton.elim ..
          exact ⟨(), s, f⟩
        · cases p
      · rcases d with rfl | ⟨_, _, _, rfl⟩ <;> replace p := Pt.wide.inj (e.injective p)
        · cases p
        · obtain ⟨a, b, -, f, -⟩ := Point.output.inj p
          rw [o] at a; obtain rfl := i (congrArg Prod.fst a); obtain rfl := ix_fin b; obtain rfl : j = 0 := Subsingleton.elim ..
          exact ⟨(), s, f⟩
    refine (pr_none _ fun z ⟨_, a, l, no, p⟩ => ?_).trans_le (by positivity)
    rcases closed l no _ with ⟨u, s, q | ⟨_, q⟩⟩ | ⟨u, c', j, s, q | ⟨_, _, _, q⟩⟩ <;> rw [q] at p
    exacts [c ⟨_, .inl p⟩, c ⟨_, .inr ⟨_, p⟩⟩, d ⟨u, c', _, .inl (by rw [← o u z]; exact p)⟩,
      d ⟨u, c', _, .inr ⟨_, _, _, by rw [← o u z]; exact p⟩⟩]
theorem card_names : Fintype.card (Fin n × Name k) ≤ n * (2 ^ k.h * (k.L + 3) + 3) := by
  rw [Fintype.card_prod, Fintype.card_fin]
  refine Nat.mul_le_mul_left _ ((Fintype.card_le_of_surjective
    (fun x : Fin 3 ⊕ Fin (2 ^ k.h) × Fin (k.L + 1) ⊕ Fin (2 * 2 ^ k.h) =>
      x.elim ![Name.seed, .own, .audit] (Sum.elim (fun y => .link y.1 y.2) .narrow))
    fun | .seed => ⟨.inl 0, rfl⟩ | .own => ⟨.inl 1, rfl⟩ | .audit => ⟨.inl 2, rfl⟩ | .link c j => ⟨.inr (.inl (c, j)), rfl⟩
        | .narrow a => ⟨.inr (.inr a), rfl⟩).trans ?_)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; exact le_of_eq (by ring)
theorem rare : (F).Rare (k.meets n) := by
  have a : pr (draws (Fin n × Name k)) (fun v => ¬ Injective v) ≤ (n * (2 ^ k.h * (k.L + 3) + 3)) ^ 2 / 2 * (1 / 2 ^ 256) := by
    refine (pr_birthday spread_node id injective_id).trans ?_
    have : (Fintype.card (Fin n × Name k) : ℝ) ≤ n * (2 ^ k.h * (k.L + 3) + 3) := by exact_mod_cast card_names
    gcongr
  have b : pr (draws (Fin n × Name k)) (fun v => ¬ (k.own ≠ 0 → Injective fun u => own fun b => v (u, b))) ≤
      if k.own = 0 then 0 else (n : ℝ) ^ 2 / 2 ^ 129 := by
    cases k with
    | chains => exact (pr_none _ fun _ h => h fun a => (a rfl).elim).le
    | table => exact le_trans (pr_mono _ fun _ h i => h fun _ => i) ((pr_birthday spread_half (fun u : Fin n => (u, Name.own))
        fun _ _ a => congrArg Prod.fst a).trans (by simp [Kind.own]; linarith))
  have c : pr (draws (Fin n × Name k)) (fun v => ¬ ∀ a < 2 ^ k.h, Injective fun u => children (fun b => v (u, b)) a) ≤
      2 ^ k.h * (n ^ 2 / 2 * (1 / 2 ^ 128) ^ 2) :=
    le_trans (pr_mono _ fun v a => by simpa [children] using a) ((pr_exists_le _ (Finset.range (2 ^ k.h)) _ fun a ha => pr_birthday₂ spread_half
      (fun u : Fin n => (u, at' k (2 * a))) (fun u => (u, at' k (2 * a + 1))) (fun _ _ a => congrArg Prod.fst a)
      (fun _ _ a => congrArg Prod.fst a) fun _ _ q => by
        have := Finset.mem_range.1 ha
        rw [at_val (by omega), at_val (by omega)] at q; simp at q).trans (by simp))
  refine le_trans (pr_mono _ fun v g => ?_) ((pr_or_le _ _ _).trans (add_le_add a ((pr_or_le _ _ _).trans (add_le_add b c))) |>.trans ?_)
  · simpa only [family, not_and_or] using g
  · have : (0 : ℝ) ≤ n ^ 2 * 2 ^ k.h := by positivity
    have : (0 : ℝ) ≤ n ^ 2 * 2 ^ k.h * k.L := by positivity
    have : (0 : ℝ) ≤ n ^ 2 := by positivity
    rw [Kind.meets, pow_succ 2 256]; nlinarith
theorem ok (inj : ∀ r, Injective (pick · r)) {δ : ℝ} (H : k.Hides n δ) : (F).Ok (k.meets n) δ where
  nonneg := ENNReal.toReal_nonneg.trans (hidden (e := e) (pick := pick) (σ := σ) (hashed := hashed) H ∅ 0 (e (.heads 0)))
  reads a v v' x := by
    rcases a with ⟨u, _ | _ | _ | ⟨c, j⟩ | a⟩ | ⟨u, t, p, m⟩ <;> simp only [family, Set.forall_mem_image] at x ⊢
    · rfl
    · simp_all [point, ins]
    · exact congrArg (fun y => e (.heads y)) (funext fun c => x ⟨c, rfl⟩)
    · induction j using Fin.lastCases with
      | last => rw [ins_top] at x; simp only [point_top, x rfl]
      | cast j => rw [ins_step] at x; simp only [point_step, own, x (.inl rfl), x (.inr rfl)]
    · by_cases h : a.1 < 2 ^ k.h <;> simp only [ins, h, if_true, if_false] at x <;>
        simp only [point, children, heads, h, if_true, if_false] <;> simp_all
    · simp_all [own, key, shown]
  below i l j hj := by
    obtain ⟨u, a⟩ := i
    obtain ⟨b, hj, rfl⟩ := hj
    rcases a with _ | _ | _ | ⟨c, j⟩ | a
    · cases hj
    · cases hj; exact Nat.one_pos
    · obtain ⟨c, rfl⟩ := hj; simp [family]
    · induction j using Fin.lastCases with
      | last => rw [ins_top] at hj; cases hj; simp [family]
      | cast j => rw [ins_step] at hj; have := j.2; rcases hj with rfl | rfl <;> simp [family] <;> omega
    · have : a.1 ≠ 0 := l
      simp only [ins] at hj; split at hj
      · rcases hj with rfl | rfl | rfl <;> (try rw [at_val (by omega)]) <;> simp only [family] <;> omega
      · rcases hj with rfl | rfl <;> simp only [family] <;> omega
  apart v a b g la lb p := by
    have i : ∀ i j, v i = v j ↔ i = j := fun _ _ => g.1.eq_iff
    have hd {u u'} (h : heads (fun b => v (u, b)) = heads fun b => v (u', b)) : u = u' :=
      congrArg Prod.fst (g.1 (congrFun h 0))
    have st (u c) (j : Fin k.L) : ∃ w, down (Salt := Salt) (Msg := Msg) (own fun b => v (u, b)) c (v (u, .link c j.succ)) = .wide w ∧
        ((∃ y, w = .step y) ∨ ∃ a b y, w = .leaf a b y) := by cases k; exacts [⟨_, rfl, .inr ⟨_, _, _, rfl⟩⟩, ⟨_, rfl, .inl ⟨_, rfl⟩⟩]
    rcases a with ⟨u, _ | _ | _ | ⟨c, j⟩ | a⟩ | ⟨u, t, q, m⟩ <;> rcases b with ⟨u', _ | _ | _ | ⟨c', j'⟩ | a'⟩ | ⟨u', t', q', m'⟩ <;>
      first | exact la.elim | exact lb.elim | skip
    all_goals replace p := e.injective p
    all_goals first | (cases p; done) | skip
    all_goals try induction j using Fin.lastCases
    all_goals try induction j' using Fin.lastCases
    all_goals try simp only [point_top, point_step] at p
    all_goals first | (cases p; done) | (obtain ⟨w, s, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩ := st _ _ _ <;> (first | rw [s] at p) <;> cases p; done) | skip
    · rw [show u = u' by simpa [i, point] using p]
    · rw [hd (Pt.heads.inj p)]
    · obtain ⟨a, b⟩ := Point.secret.inj (Pt.wide.inj p)
      rw [show u = u' by simpa [i] using a, ix_fin b]
    · rename_i j j'
      cases k with
      | table =>
        obtain ⟨a, b, -⟩ := Point.leaf.inj (Pt.wide.inj p)
        rw [g.2.1 (Nat.succ_ne_zero 15) a, ix_fin b, Subsingleton.elim j j']
      | chains =>
        obtain ⟨rfl, a⟩ := Prod.mk.inj (g.1 (Point.step.inj (Pt.wide.inj p)))
        obtain ⟨rfl, b⟩ := Name.link.inj a
        rw [Fin.succ_injective _ b]
    · obtain ⟨-, b, c⟩ := Pt.narrow.inj p
      obtain rfl : a = a' := Fin.ext (ix_inj (a.2.trans_le (two_le k)) (a'.2.trans_le (two_le k)) b)
      split_ifs at c with h
      · rw [g.2.2 a h (join.injective c)]
      · rw [show u = u' from congrArg Prod.fst (g.1 c)]
    · obtain ⟨a, b, c, d, rfl⟩ := Point.output.inj (Pt.wide.inj p)
      obtain rfl : q = q' := Prod.ext (ix_fin b) (Fin.ext (by
        have := q.2.2; have := q'.2.2; have := L_lt k; have := ix_inj (by omega) (by omega) c; omega))
      obtain rfl : u = u' := by
        cases k
        exacts [g.2.1 (Nat.succ_ne_zero 15) (congrArg Prod.fst a), congrArg Prod.fst (g.1 d)]
      rw [inj _ (congrArg Prod.snd a)]
  rare := rare
  hidden := hidden H
end Vrf.Hash.Audit.Secret
