import Vrf.Transparency.Proof.Bytes.Hide.Count
/-! # Hiding on bytes -/
noncomputable section
namespace Vrf.Transparency.Bytes
open Classical Common Vrf.Vole Vrf.Vole.Gadget Vrf.Vole.Sound Function Nizk
open Fintype (card)
open scoped ENNReal
variable {cap cn : ℕ} {h : ∀ long, Builds long} {D t : ℕ} {L : List (St × Wit)} {l : Sim h cap D cn} {log asked : Lg cap} {s : St} {w : Wit}

def digs (J : List Done) (log : Lg cap) : Finset ℕ := (log.map (fun y : Σ z, Ans cap z => match y.1 with | .last d _ => d | _ => 0) ++ J.map Done.dig).toFinset
def olds (J : List Done) (log : Lg cap) : Finset Pt := (log.map Sigma.fst ++ J.flatMap fun j => (Finset.univ : Finset G.E).toList.map j.mark).toFinset
theorem digs_le (J) : (digs J log).card ≤ log.length + J.length := (List.toFinset_card_le _).trans (by simp)
theorem olds_le (J : List Done) : (olds J log).card ≤ log.length + 312 * J.length := (List.toFinset_card_le _).trans (by
  simp only [List.length_append, List.length_map, List.length_flatMap, Finset.length_toList, Finset.card_univ, List.map_const',
    List.sum_replicate_nat, mul_comm]
  exact (congrArg (_ + _ * ·) card_E).le)
def sum3 (L : List (St × Wit)) (l : Sim h cap D cn) (log asked : Lg cap) : ℝ≥0∞ :=
  ind (∃ y ∈ l, y.2 = none) + ind (clash (jobs (firsts h cap D L) l) log) + ind (meet (jobs (firsts h cap D L) l) log asked)
def crowd (t n : ℕ) (l : Sim h cap D cn) : ℝ≥0∞ := ∑ σ : Word 128, sets (card (Word 128) : ℝ≥0∞)⁻¹ (cnt l σ) n (t + 1)
variable (hc : 2 ^ 15 + 320 * D ≤ cap) (hn : cn ≤ 2 ^ 32)
/-- What one new proof adds to the three events. -/
theorem sum3_new (ex : KeysExact) (g : Served h cap D s) (r : rel s w) (al : (firsts h cap D L).map Prod.fst = l.map Sigma.fst) {σ T x}
    (hx : x ∈ (lawWith (ro (law cap)) (record (Veil.tail ((jobOf h D s).F.faker cn) (jobOf h D s).s
      ((jobOf h D s).L.say (jobOf h D s).s (Sum.elim 0 (str h cap D s w))) σ σ) log) T).support) :
    let J := jobs (firsts h cap D L) l
    sum3 ((s, w) :: L) (out s l x.1.1).2 x.1.2 asked ≤ sum3 L l log asked + (ind (x.1.1 = none) + ind (∃ f ∈ x.1.1, (neatOf hc hn g).key f.1.h ∈ digs J log) +
      ind (∃ f ∈ x.1.1, ∃ z ∈ olds J log, ∃ e, z = (veilOf hc hn g).labelPt σ e (f.2.2.2.lab e) ∨
        z = (veilOf hc hn g).labelPt σ e (f.2.2.2.lab e + (jobOf (cap := cap) h D s).S.cut (Sum.elim 0 (str h cap D s w))))) ∧
    ∀ f ∈ x.1.1, f.1.σ = σ := by
  intro J
  have or {a b c : Prop} (e : a → b ∨ c) : ind a ≤ ind b + ind c := (ind_mono e).trans (ind_or_le ..)
  have sh {a b c a' b' c' : ℝ≥0∞} : a + a' + (b + b') + (c + c') = a + b + c + (a' + b' + c') := by ring
  unfold sum3; rw [firsts_cons g]
  rcases Veil.after (neatOf hc hn g) hx with e | ⟨f, e, sg, nt, new⟩
  · rw [e]
    exact ⟨(add_le_add (add_le_add (or fun _ => .inr rfl) le_self_add) le_self_add).trans_eq sh, nofun⟩
  rw [e]
  refine ⟨(add_le_add (add_le_add (or fun ⟨y, m, a⟩ => .inl ⟨y, (List.mem_cons.1 m).resolve_left (by rintro rfl; cases a), a⟩) (or ?_)) (or ?_)).trans_eq sh,
    fun _ c => by cases c; exact sg⟩
  · have d {i} (m : ∃ y ∈ log, y.1 = .last f.1.h.1 i) : f.1.h.1 ∈ digs J log := let ⟨y, m, a⟩ := m
      List.mem_toFinset.2 (List.mem_append_left _ (List.mem_map.2 ⟨y, m, by rw [a]⟩))
    rintro (⟨j, hj, z, hz, a⟩ | a)
    · have old := (new z hz).resolve_right fun c => c.1 (ground_sort a)
      rcases List.mem_cons.1 hj with rfl | hj
      · obtain ⟨i, a, -⟩ := a; exact .inr ⟨f, rfl, d ⟨z, old, a⟩⟩
      · exact .inl (.inl ⟨j, hj, z, old, a⟩)
    · refine or_iff_not_imp_right.2 fun c => .inr fun p => a (List.pairwise_cons.2 ⟨fun j hj o => c ⟨f, rfl, ?_⟩, p⟩)
      exact List.mem_toFinset.2 (List.mem_append_right _ (List.mem_map.2 ⟨j, hj, o.symm⟩))
  · have mk (e) : (done s w f.1 l.length).mark e = (veilOf hc hn g).labelPt σ e (f.2.2.2.lab e +
        (jobOf (cap := cap) h D s).S.cut (Sum.elim 0 (str h cap D s w))) := by rw [← sg, ← nt]; rfl
    have o₁ {z} (m : z ∈ log) : z.1 ∈ olds J log := List.mem_toFinset.2 (List.mem_append_left _ (List.mem_map_of_mem m))
    have o₂ {j} (m : j ∈ J) (e) : j.mark e ∈ olds J log := List.mem_toFinset.2 (List.mem_append_right _
      (List.mem_flatMap.2 ⟨j, m, List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ e))⟩))
    rintro (⟨j, hj, z, hz, ⟨k, a⟩, b⟩ | a)
    · rcases List.mem_cons.1 hj with rfl | hj
      · rcases new z hz with old | ⟨-, c⟩
        · exact .inr ⟨f, rfl, _, o₁ old, k, .inr (a.trans (mk k))⟩
        · obtain ⟨k', c⟩ := c (by rw [a]; rfl)
          obtain ⟨rfl, c⟩ := Item.labelPt_inj _ ((mk k).symm.trans (a.symm.trans c))
          exact ((str_honest ex g r).2.2.1 (add_eq_left.1 c)).elim
      · rcases new z hz with old | ⟨-, c⟩
        · exact .inl (.inl ⟨j, hj, z, old, ⟨k, a⟩, b⟩)
        · obtain ⟨k', c⟩ := c (by obtain ⟨_, _, _, _, rfl, -⟩ := mem_jobs al hj; rw [a]; rfl)
          exact .inr ⟨f, rfl, _, o₂ hj k, k', .inl (a.symm.trans c)⟩
    · exact or_iff_not_imp_right.2 fun c => .inr fun p => a (List.pairwise_cons.2 ⟨fun j hj k k' o =>
        c ⟨f, rfl, _, o₂ hj k', k, .inr (o.symm.trans (mk k))⟩, p⟩)
theorem crowd_new {n} {b : Option (All h cap D cn s)} {σ : Word 128} (e : ∀ f ∈ b, f.1.σ = σ) : crowd t n (out s l b).2 ≤
    ∑ a : Word 128, (sets (card (Word 128) : ℝ≥0∞)⁻¹ (cnt l a) n (t + 1) + ind (σ = a) * sets (card (Word 128) : ℝ≥0∞)⁻¹ (cnt l a) n t) := by
  refine Finset.sum_le_sum fun a _ => ?_
  rw [show cnt (out s l b).2 a = _ from List.countP_cons]
  split
  · next c =>
    obtain ⟨m, hm, c⟩ := of_decide_eq_true c
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 hm
    rw [sets_succ, ind_pos ((e f hf).symm.trans (Fin.ext c)), one_mul]; rfl
  · exact le_self_add
/-- The price of one proof, with N calls in all and n proofs. -/
def price (cap cn D N n : ℕ) : ℝ≥0∞ := .ofReal ((lookup (cap := cap) false 0 true).faker cn).stuck +
  ((N + most D : ℕ) * (2 ^ 256)⁻¹ + (N + n : ℕ) * (2 ^ 256)⁻¹) + (N + 312 * n : ℕ) * (2 * (2 ^ 256)⁻¹)
include hc hn in
theorem prove_step (ex : KeysExact) (g : Served h cap D s) (r : rel s w) (al : (firsts h cap D L).map Prod.fst = l.map Sigma.fst) {T N n k}
    (m : Mirror log T) (hN : log.length ≤ N) (hl : l.length ≤ n) :
    mean (lawWith (ro (law cap)) (record ((jobOf h D s).whole cn (str h cap D s w)) log) T) (fun x =>
      sum3 ((s, w) :: L) (out s l x.1.1).2 x.1.2 asked + crowd t k (out s l x.1.1).2) ≤ sum3 L l log asked + price cap cn D N n + crowd t (k + 1) l := by
  have kd := kind s g.1
  have jl := (jobs_length (firsts h cap D L) l).trans hl
  refine (mean_bind ..).trans_le ((mean_mono _ (g' := fun σ : Word 128 => sum3 L l log asked + (.ofReal ((lookup (cap := cap) false 0 true).faker cn).stuck +
    ((N + most D : ℕ) * (2 ^ 256)⁻¹ + (N + n : ℕ) * (2 ^ 256)⁻¹) + ∑ z ∈ olds (jobs (firsts h cap D L) l) log, ind (z.salt = some σ.val) * (2 / 2 ^ 128)) +
    ∑ a : Word 128, (sets (card (Word 128) : ℝ≥0∞)⁻¹ (cnt l a) k (t + 1) + ind (σ = a) * sets (card (Word 128) : ℝ≥0∞)⁻¹ (cnt l a) k t))
    fun σ _ => ?_).trans ?_)
  · refine (mean_mono _ fun x hx => add_le_add (sum3_new hc hn ex g r al hx).1 (crowd_new (sum3_new (asked := asked) hc hn ex g r al hx).2)).trans ?_
    rw [mean_add_const, mean_add, mean_const, mean_add, mean_add]
    refine add_le_add_left (add_le_add_right (add_le_add (add_le_add (Veil.none_rare (veilOf hc hn g))
      ((Veil.ground_rare (neatOf hc hn g) _ (m.size.trans (Nat.cast_le.2 hN))).trans (add_le_add ?_ ?_)))
      (Veil.label_rare _ _ (fun z e => ?_) fun c hc' z => Item.spread_salt (kd.cost.2.1.trans hc) (str_honest ex g r).2.2.2 _ σ c hc' z)) _) _
    · rw [div_eq_mul_inv]
      refine mul_le_mul' (Nat.cast_le.2 ?_) (ENNReal.inv_le_inv.2 ?_)
      · have := kd.cost.1
        rw [Item.width, card_E']
        show _ + (_ + (_ + (jobOf (cap := cap) h D s).cols + (jobOf (cap := cap) h D s).reqs + (jobOf (cap := cap) h D s).more + 5)) ≤ _
        unfold most; omega
      · rw [Fintype.card_fun, Fintype.card_fin, show card (jobOf (cap := cap) h D s).S.K = 2 ^ 128 from Math.Gf.card]
        exact_mod_cast Nat.pow_le_pow_right (n := 2 ^ 128) (by norm_num) (show 2 ≤ 8 by norm_num)
    · gcongr; exact (digs_le _).trans (by omega)
    · obtain ⟨y, a, rfl⟩ := m.2 z e
      exact List.mem_toFinset.2 (List.mem_append_left _ (List.mem_map_of_mem a))
  rw [mean_add, mean_add, mean_const, mean_add, mean_const, mean_sum, mean_sum]
  refine add_le_add (add_le_add_right (add_le_add_right ((Finset.sum_le_card_nsmul _ _ (2 * (2 ^ 256)⁻¹) fun z _ => ?_).trans ?_) _) _)
    (Finset.sum_le_sum fun a _ => ?_)
  · rw [mean_mul_const]
    refine (mul_le_mul_left (c := (2 ^ 128 : ℝ≥0∞)⁻¹) ((mean_ind_mono _ (E' := (· = word 128 (z.salt.getD 0))) fun σ _ e => ?_).trans ?_) _).trans_eq ?_
    · rw [e]; exact Fin.ext (Nat.mod_eq_of_lt σ.2).symm
    · simp only [mean_ind_eq, unif_apply, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, le_refl]
    · rw [div_eq_mul_inv, mul_left_comm, ← ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num)), ← pow_add]
  · rw [nsmul_eq_mul]; gcongr; exact (olds_le _).trans (by omega)
  · rw [mean_add, mean_const, mean_mul_const, mean_ind_eq, unif_apply]; rfl
theorem sim_leaves (l : Sim h cap D cn) : Leaves (fun r => Served h cap D s ∧ (∃ m, r.2 = ⟨s, m⟩ :: l) ∨ ¬ Served h cap D s ∧ r.2 = l)
    ((system h D t cn).simulate s l) := by
  by_cases g : Served h cap D s
  · simp only [system]
    rw [if_pos (by exact g)]
    exact Hop.leaves_bind (Hop.leaves_true _) fun m _ => Or.inl ⟨g, m, rfl⟩
  · rw [sim_skip g]; exact .inr ⟨g, rfl⟩
theorem query_step (al : (firsts h cap D L).map Prod.fst = l.map Sigma.fst) {z v} (e : (system h D t cn).set l z = none) :
    sum3 L l (⟨z, v⟩ :: log) (⟨z, v⟩ :: asked) ≤ sum3 L l log asked := by
  refine add_le_add (add_le_add_right (ind_mono (Or.imp_left fun ⟨j, hj, y, hy, a⟩ => ⟨j, hj, y, (List.mem_cons.1 hy).resolve_left ?_, a⟩)) _)
    (ind_mono (Or.imp_left fun ⟨j, hj, y, hy, a, b⟩ => ⟨j, hj, y, (List.mem_cons.1 hy).resolve_left fun c => b _ (.head _) (c ▸ rfl), a,
      fun x hx => b x (.tail _ hx)⟩))
  rintro rfl
  obtain ⟨_, _, _, _, rfl, -, -, m⟩ := mem_jobs al hj
  obtain ⟨i, rfl, b⟩ := a
  exact set_full m b e
theorem sums (q n M t : ℝ) (hq : 0 ≤ q) (hn : n = 0 ∨ 1 ≤ n) (hM : 2 ^ 17 ≤ M) (ht : 0 ≤ t) :
    (q + n * M) * (t / 2 ^ 128) + n * (t * (45056 / 2 ^ 128)) ≤ t * (q + 2 * n * M) / 2 ^ 128 ∧
    n * ((q + n * M + M) + (q + n * M + n) + (q + n * M + 312 * n) * 2) ≤ (q + 2 * n * M) ^ 2 := by
  rcases hn with rfl | hn
  · exact ⟨le_of_eq (by ring), by rw [zero_mul]; positivity⟩
  have a : n * 2 ^ 17 ≤ n * M := by gcongr
  have b : M ≤ n * M := le_mul_of_one_le_left (by linarith) hn
  constructor
  · rw [show (q + n * M) * (t / 2 ^ 128) + n * (t * (45056 / 2 ^ 128)) = t * (q + n * M + n * 45056) / 2 ^ 128 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) ht) (by positivity)
  · calc _ ≤ n * (5 * (q + 2 * n * M)) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      _ ≤ _ := by rw [← mul_assoc, sq]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by nlinarith)
theorem hides (ex : KeysExact) : Hides := by
  intro cap h D t cn hc ht hn G RG E B q n hB
  have st : 0 ≤ ((lookup (cap := cap) false 0 true).faker cn).stuck := ENNReal.toReal_nonneg
  refine (veiling h t hc hn ex n).slack E B hB.2 ⟨fun _ a => (a rfl).elim, by simp [system], rfl, fun _ _ _ => rfl, fun _ _ _ a => (a rfl).elim,
    fun _ _ _ => rfl⟩ (by positivity) ?_
  let N := q + n * most D
  let C : ℝ≥0∞ := N * (t * (2 ^ 128)⁻¹) + n * (t * (45056 * (2 ^ 128)⁻¹))
  have calls := (lawful cap h D t cn).2.simulate
  refine ((system h D t cn).potential (law cap) (most D) N
    (Inv := fun k L u => (firsts h cap D L).map Prod.fst = List.map Sigma.fst u ∧ List.length u + k ≤ n ∧ ∀ x ∈ L, rel x.1 x.2)
    (f := fun L u => mean (unif (Ω cap n)) fun ω => ind (bad L u.sim u.log ω ∧ ¬ ∃ x ∈ L, ∃ z ∈ u.asked, (x.1, x.2) ∈ (system h D t cn).guess u.sim z))
    (Ψ := fun _ k L u _ => sum3 L u.sim u.log u.asked + crowd t k u.sim + (k * price cap cn D N n + C))
    (fun q k L u T z _ i => mean_le _ fun r hr => ?_) (fun q k L u T s w f i a => ?_) (fun k L u s w i a => leaves_mono (sim_leaves u) ?_)
    (fun _ _ _ i => ⟨i.1, by omega, i.2.2⟩) (fun _ _ _ _ _ => add_le_add (add_le_add_right (Finset.sum_le_sum fun _ _ => le_self_add) _) (by gcongr; omega))
    (fun _ k L u _ f i => ?_) E B hB le_rfl ⟨rfl, by simp [system], nofun⟩).trans ?_
  · unfold System.query at hr
    rcases e : (system h D t cn).set u.sim z with _ | v <;> simp only [e] at hr
    · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr
      exact add_le_add_left (add_le_add_left (query_step i.1 e) _) _
    · rw [mem_lawWith_pure.1 hr]
      exact add_le_add_left (add_le_add_left (add_le_add_right (ind_mono (Or.imp_left fun ⟨j, hj, y, hy, a, b⟩ =>
        ⟨j, hj, y, hy, a, fun x hx => b x (.tail _ hx)⟩)) _) _) _
  · by_cases g : Served h cap D s
    · rw [record_same g w u.sim u.log, mean_lawWith_map, mean_add_const]
      refine (add_le_add_left (prove_step hc hn ex g a.1 i.1 f.1 (N := N) (n := n) (by have := f.2 calls; omega) (by omega)) _).trans_eq ?_
      push_cast; ring
    · rw [show (system h D t cn).simulate s u.sim = _ from sim_skip g u.sim]
      refine (mean_pure ..).trans_le (add_le_add (add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun _ _ => le_self_add)) (by gcongr; omega))
      unfold sum3; rw [firsts_skip g]; rfl
  · rintro r (⟨g, m, e⟩ | ⟨g, e⟩) <;> rw [e]
    · exact ⟨by rw [firsts_cons g]; exact congrArg (s :: ·) i.1, (Nat.succ_add_eq_add_succ ..).trans_le i.2.1, List.forall_mem_cons.2 ⟨a.1, i.2.2⟩⟩
    · exact ⟨by rw [firsts_skip g]; exact i.1, by have := i.2.1; omega, List.forall_mem_cons.2 ⟨a.1, i.2.2⟩⟩
  · refine (bad_le ex i.1 (by have := i.2.1; omega) i.2.2 (N := N) (by have := f.2 calls; omega)).trans (add_le_add (add_le_add_right ?_ _) le_add_self)
    by_cases c : ∃ σ, t < cnt u.sim σ
    swap
    · rw [ind_neg c]; exact zero_le
    obtain ⟨σ, c⟩ := c
    obtain ⟨y, -, b⟩ := List.countP_pos_iff.1 (c.trans_le' t.zero_le)
    obtain ⟨m, -, rfl⟩ := of_decide_eq_true b
    refine (ind_le_one _).trans (le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (α := Word 128) m.σ)))
    exact le_trans (by exact_mod_cast Nat.choose_pos c) (choose_le_sets ..)
  have z : sum3 (h := h) (cap := cap) (D := D) (cn := cn) [] [] [] [] = 0 := by simp [sum3, clash, meet, jobs, firsts, ind]
  have c : crowd (h := h) (cap := cap) (D := D) (cn := cn) t n [] = n.choose (t + 1) * ((2 ^ 128) ^ t)⁻¹ := by
    show ∑ _a : Word 128, sets _ 0 n (t + 1) = _
    rw [sets_start, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, pow_succ _ t, mul_left_comm, mul_left_comm (card (Word 128) : ℝ≥0∞),
      ENNReal.mul_inv_cancel (by simp) (by simp), mul_one, ← ENNReal.inv_pow, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  refine le_of_eq_of_le (congrArg₂ (· + · + (n * price cap cn D N n + C)) z c) ((ENNReal.le_ofReal_iff_toReal_le ?_ (by positivity)).2 ?_)
  · unfold price; finiteness
  obtain ⟨a, b⟩ := sums q n (most D) t q.cast_nonneg (by rcases n with _ | n <;> simp) (by unfold most; push_cast; norm_num) t.cast_nonneg
  unfold price
  simp (disch := finiteness) only [C, N, ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal st, ENNReal.toReal_zero]
  push_cast
  have := div_le_div_of_nonneg_right b (show (0 : ℝ) ≤ 2 ^ 256 by positivity)
  simp only [div_eq_mul_inv] at *
  linarith
end Vrf.Transparency.Bytes
