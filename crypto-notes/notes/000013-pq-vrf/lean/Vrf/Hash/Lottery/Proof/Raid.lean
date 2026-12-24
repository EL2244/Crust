import Vrf.Hash.Lottery.Proof.Celled
/-! # Secrecy with corruption -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Function Common.Prog Common.Subgaussian Quantum Quantum.Textbook Vrf.Core
namespace Terms
variable {X : Type} (T : Terms) {n : ℕ} (e : Point Node Node Draw ↪ X) (account : Fin n → Node) (M : (T.trees e n).Sim)
/-- All acts open candidates of L in slots below u, or corrupt an owner in C. -/
def Spared (L : Held n) (u : Fin n → ℕ → ℕ) (C : List (Fin n)) (l : T.Acts e n) : Prop := ∀ a ∈ l, (∃ i ∈ C, a = (.corrupt i, true)) ∨
  ∃ i c d, a = (.prove i (T.position (c.slot / T.window) c.spent, d) (), true) ∧ c ∈ L i ∧ c.slot < u i (T.chain c.slot)
variable {T e}
theorem Spared.mono {L u u' C l} (h : T.Spared e L u C l) (k : ∀ (i : Fin n) j, u i j ≤ u' i j) : T.Spared e L u' C l := fun a ha =>
  (h a ha).imp_right fun ⟨i, c, d, x, y, z⟩ => ⟨i, c, d, x, y, z.trans_le (k i _)⟩
theorem Spared.more {L : Held n} {u C l} (h : T.Spared e L u C l) (i) : T.Spared e L u (i :: C) l := fun a ha =>
  (h a ha).imp_left fun ⟨j, x, y⟩ => ⟨j, .tail _ x, y⟩
theorem Spared.take {L : Held n} {u C l} (h : T.Spared e L u C l) (i) : T.Spared e L u (i :: C) ((.corrupt i, true) :: l) := fun a ha =>
  (List.mem_cons.1 ha).elim (fun k => .inl ⟨i, .head _, k⟩) (h.more i a)
theorem Spared.cons {L : Held n} {u C l i c β} (h : T.Spared e L u C l) (hc : c ∈ L i) (hu : c.slot < u i (T.chain c.slot)) :
    T.Spared e L u C ((T.opening e account β i c, true) :: l) := fun a ha =>
  (List.mem_cons.1 ha).elim (fun k => .inr ⟨i, c, _, k, hc, hu⟩) (h a)
theorem Spared.under {L : Held n} {u C l} (h : T.Spared e L u C l) {x : T.En e (n := n)} (o : System.Opened l x) :
    (∃ c ∈ L x.1, c.slot < u x.1 (T.chain c.slot) ∧ T.Under c x.2.1) ∨ x.1 ∈ C := by
  obtain ⟨l', s, ⟨l'', a, -⟩ | ⟨y, a, b, k⟩⟩ := o
  · obtain ⟨i, c, q⟩ | ⟨i, c, d, q, -⟩ := h _ (s.subset (a.subset List.mem_cons_self)) <;> cases q
    exact .inr c
  · obtain ⟨i, c, q⟩ | ⟨i, c, d, q, r⟩ := h _ (s.subset b) <;> cases q
    exact .inl ⟨c, r.1, r.2, k.elim (fun k => k ▸ ⟨rfl, le_rfl⟩) id⟩
variable (T e)
theorem cand_spared (G) {b : T.Marks e (n := n)} {C} (hb : ∀ k u, b[k]? = some u → T.Spared e (T.rows G) (fun _ _ => k * T.epoch) C u.2)
    (i) (hi : i ∉ C) {t : Fin T.slots} (h : T.Due (b.map Prod.fst) t) :
    (T.drawn e account M G).cand b i t = pure ((T.rows G i).find? (·.slot = t.val)) := by
  have a : (T.drawn e account M G).cand b i t = T.candidate (fun x => (T.drawn e account M G).tab b (i, x)) (account i) _ t :=
    (congrArg (Prog.via _) (T.cand_celled e account M b i t)).trans (T.sim_candidate (Sim.via _) (fun _ => rfl) ..)
  have r0 {skip} : T.Reach skip (T.start 0) (T.start (t / T.window)) := T.reach_start _ (by simp) fun _ => rfl
  have key (v s) (r : T.Reach (fun s => T.gap (G (i, T.cell false s))) (T.start (t / T.window)) s) (l : s.slot < t + 1) :
      (T.drawn e account M G).tab b (i, T.input (account i) (known (b.map Prod.fst)) v s) = pure (G (i, T.cell v s)) := by
    have l1 : s.slot < T.slots := by omega
    have ep : (ix (s.slot / T.epoch)).val = s.slot / T.epoch := Nat.mod_eq_of_lt (by have := T.epoch_small l1; omega)
    have lt : s.slot / T.epoch < b.length := by
      have : s.slot / T.epoch ≤ t / T.epoch := Nat.div_le_div_right (by omega)
      simp only [Due, List.length_map] at h; omega
    have tm : T.Timely e account b (i, T.input (account i) (known (b.map Prod.fst)) v s) := by
      refine ⟨rfl, b[s.slot / T.epoch].2, by simp only [input, ep]; simp [known, lt], fun o => ?_⟩
      obtain ⟨c, c1, c2, c3⟩ := ((hb _ _ (List.getElem?_eq_getElem lt)).under o).resolve_right hi
      have r := r0.trans T r
      exact (T.past_of_reach c1 r (c2.trans_le (Nat.div_mul_le_self ..))).not_under T (T.mem_small T.places.1 c1)
        ⟨l1, r.good T T.places.1⟩ c3
    show Prog.via _ (shift _ _ >>= _) = _
    rw [shift, label, if_pos tm]; rfl
  rw [a, candidate, schedule, T.run_pure (skip := fun s => T.gap (G (i, T.cell false s))) (value := fun s => G (i, T.cell true s))
    fun s r l => ⟨by rw [key _ s r l, map_pure], key _ s r l⟩, map_pure, T.find_whole t.2, rows, onCells]
theorem raid_informed (G) (A : T.Raider n X) :
    (T.drawn e account M G).raid account A = (T.informed e M (T.drawn e account M G) (T.rows G)).raid account A := by
  unfold Way.raid
  refine congrArg _ (funext fun y => Eq.symm ?_)
  refine seize_inv id (fun (s : T.St e M) C => T.Spared e (T.rows G) (fun _ _ => s.2.2.length * T.epoch) C s.2.1 ∧
    ∀ k u, s.2.2[k]? = some u → T.Spared e (T.rows G) (fun _ _ => k * T.epoch) C u.2) (fun x s C hs hx => ?_)
    (fun i s C hs => by exact ⟨id_map' _, leaves_map (fun _ => by exact ⟨hs.1.take i, fun k u h => (hs.2 k u h).more i⟩) _⟩) _ _ _
    ⟨by simp [Spared], by simp⟩
  simp only [id, Prod.mk.eta, id_map']
  rcases x with x | b | ⟨i, t⟩ | ⟨i, t, r⟩
  · exact ⟨rfl, leaves_map (fun _ => by exact hs) _⟩
  · refine ⟨rfl, hs.1.mono fun _ _ => by simp [Nat.add_mul], fun k u h => ?_⟩
    rcases Nat.lt_or_ge k s.2.2.length with c | c
    · exact hs.2 k u (by rwa [List.getElem?_append_left c] at h)
    · rw [List.getElem?_append_right c] at h
      obtain ⟨c', rfl⟩ := List.getElem?_eq_some_iff.1 h
      exact (by simpa using hs.1 : T.Spared e _ _ _ _).mono fun _ _ => Nat.mul_le_mul_right _ c
  · simp only [Way.host]; split_ifs with d
    · rw [T.cand_spared e account M G hs.2 i (hx _ rfl) d]; exact ⟨rfl, hs⟩
    · exact ⟨rfl, hs⟩
  · simp only [Way.host]; split_ifs with d
    · rw [T.cand_spared e account M G hs.2 i (hx _ rfl) d]
      refine ⟨rfl, ?_⟩
      simp only [informed, pure_bind]
      cases f : (T.rows G i).find? (·.slot = t.val) with
      | none => exact hs
      | some c =>
        dsimp only; split_ifs
        · have := T.lt_of_due d
          exact leaves_map (fun _ => ⟨hs.1.cons account (of_find f).1 (by simpa [(of_find f).2] using this), hs.2⟩) _
        · exact hs
    · exact ⟨rfl, hs⟩
def aftermath (A : T.Raider n X) (L : Held n) (G : Fin n × T.Cell → Node) : PMF Prop :=
  lazy (both (T.sides e M) fun _ => unif Node) ((T.informed e M (T.drawn e account M G) L).raid account A) fun _ => none
theorem prey_eq (A : T.Raider n X) : (rom X).law (((T.chains e n).game fun _ => unif Node).run ((T.raidLayer e account).run A) ()) =
    (pi fun _ => unif Node).bind fun G => T.aftermath e account (T.tamed e n) A (T.rows G) G := by
  rw [T.raid_plain e account, raid_celled]
  generalize T.tamed e n = M
  have := lazy_early (both (T.sides e M) fun _ => unif Node) (fun _ : Fin n × T.Cell => unif Node) .inr
    (fun _ _ _ a b => Sum.inr_injective (a.trans b.symm)) ((T.celled e account M).raid account A)
  rw [show fill Sum.inr = call from funext fun | .inl _ => rfl | .inr _ => rfl, via_self] at this
  exact this.trans (congrArg _ (funext fun G => by rw [Way.raid_via, ← drawn, raid_informed, aftermath]))

theorem under_spared {α} (G) {u C l} (h : T.Spared e (T.rows G) u C l) (hC : ∀ i ∈ C, ∀ k, T.slots ≤ u i k) (b)
    (p : (T.trees e n).Reads M.V α) :
    T.under e account M l b (T.below (T.rows G) u) p = (T.brushed e account M (T.rows G)).reads b l p := by
  unfold under Way.reads
  congr 1; funext z
  rcases z with w | x
  · rfl
  · dsimp only; split_ifs with o k
    · have : T.paint (T.below (T.rows G) u x.1) (x.2.1, x.2.2.value, x.2.2.epoch) (T.start 0) =
          T.paint (T.rows G x.1) (x.2.1, x.2.2.value, x.2.2.epoch) (T.start 0) := by
        obtain ⟨c, c1, c2, c3⟩ | c := h.under o
        · exact T.paint_chain c1 (fun c' a b => decide_eq_true (a ▸ b.trans_lt c2)) c3
        · exact congrArg (T.paint · _ _) (List.filter_eq_self.2 fun c' a =>
            decide_eq_true ((T.mem_small (s := T.start 0) T.places.1 a).1.trans_le (hC _ c _)))
      show _ = some <$> Prog.via _ (shift _ _ >>= _)
      rw [shift, label, if_pos k, this]
      show _ = some <$> (fill (T.brush _) (.inr _) >>= _)
      rw [fill, brush]
      cases T.paint _ _ _ <;> rfl
    · show _ = some <$> Prog.via _ (shift _ _ >>= _)
      rw [shift, label, if_neg k]; rfl
    · rfl
omit M
def robs (A : T.Raider n X) (L : Held n) : Prog _ (T.SideV e (T.tamed e n)) Prop := (T.robber e account).start >>= fun y =>
  Prod.fst <$> (A y.1).serve ((T.robber e account).game T).host ((y.2, [], L, fun _ _ => 0), [])
theorem robs_eq (G) (A : T.Raider n X) :
    T.robs e account A (T.rows G) = (T.brushed e account (T.tamed e n) (T.rows G)).raid account A := by
  refine (bind_map_left ..).trans ?_
  rw [show (fun _ => []) = T.below (T.rows G) fun _ _ => 0 from funext fun i => by simp [below],
    T.under_spared e account _ G (C := []) (by simp [Spared]) nofun]
  refine congrArg _ (funext fun y => ?_)
  refine seize_inv (h := ((T.sim e account (T.tamed e n)).game T).host) (take := fun i s =>
      let upto j k := if j = i then T.slots else s.2.2.2 j k
      (fun y => (y.1, y.2, s.2.1, s.2.2.1, upto)) <$> (T.robber e account).seed i s.1 (T.below s.2.2.1 upto))
    (fun s : T.St e (T.tamed e n) × List Node × Held n × (Fin n → ℕ → ℕ) => s.1) (fun s C => s.2.1 = s.1.2.2.map Prod.fst ∧
    s.2.2.1 = T.rows G ∧ T.Spared e (T.rows G) s.2.2.2 C s.1.2.1 ∧ ∀ i ∈ C, ∀ k, T.slots ≤ s.2.2.2 i k)
    (fun x s C hs _ => ?_) (fun i s C hs => ?_) _
    ((y.2, [], []), [], T.rows G, fun _ _ => 0) [] ⟨rfl, rfl, by simp [Spared], by simp⟩
  all_goals
    obtain ⟨s, _, _, u⟩ := s
    dsimp only at hs
    obtain ⟨rfl, rfl, hs, hC⟩ := hs
  swap
  · have c : ∀ j ∈ i :: C, ∀ k, T.slots ≤ if j = i then T.slots else u j k := fun j hj k => by
      split_ifs with a
      exacts [le_rfl, hC j ((List.mem_cons.1 hj).resolve_left a) k]
    have w : T.Spared e (T.rows G) (fun j k => if j = i then T.slots else u j k) (i :: C) ((.corrupt i, true) :: s.2.1) := fun a ha => by
      refine ((hs.take i) a ha).imp_right fun ⟨j, c, d, x, y, z⟩ => ⟨j, c, d, x, y, ?_⟩
      dsimp only; split_ifs
      exacts [(T.mem_small T.places.1 y).1, z]
    simp only [robber, Way.take, T.under_spared e account _ G w c]
    constructor
    · exact (map_twice ..).trans (map_twice ..)
    · exact map_twice .. ▸ leaves_map (fun _ => by exact ⟨rfl, rfl, w, c⟩) _
  rcases x with x | b | ⟨i, t⟩ | ⟨i, t, r⟩
  · simp only [Sim.game, sim, Way.host, T.under_spared e account _ G hs hC, Functor.map_map]
    exact ⟨map_twice .., leaves_map (fun _ => by exact ⟨rfl, rfl, hs, hC⟩) _⟩
  · exact ⟨rfl, by simp [sim], rfl, hs, hC⟩
  · simp only [Sim.game, Way.host]; split_ifs <;> exact ⟨rfl, rfl, rfl, hs, hC⟩
  · simp only [Sim.game, Way.host, brushed, Way.via, informed, via_pure, pure_bind]
    cases f : (T.rows G i).find? (·.slot = t.val) with
    | none => exact ⟨by split_ifs <;> rfl, rfl, rfl, hs, hC⟩
    | some c =>
      dsimp only
      by_cases d : T.Due (s.2.2.map Prod.fst) t <;> by_cases a : T.allows r ∧ T.admits r c.output <;>
        simp only [d, a, and_self, true_and, false_and, if_true, if_false]
      · have w := (hs.mono (u' := fun j k => if j = i ∧ k = T.chain t then max (u j k) (t + 1) else u j k) fun j k => by
          split_ifs <;> simp).cons account (β := known (s.2.2.map Prod.fst)) (of_find f).1 (by simp [(of_find f).2])
        have c : ∀ j ∈ C, ∀ k, T.slots ≤ if j = i ∧ k = T.chain t then max (u j k) (t + 1) else u j k := fun j hj k => by
          have := hC j hj k; split_ifs <;> omega
        simp only [sim, T.under_spared e account _ G w c]
        constructor
        · exact (map_twice ..).trans (map_twice ..)
        · exact map_twice .. ▸ leaves_map (fun _ => by exact ⟨rfl, rfl, w, c⟩) _
      all_goals exact ⟨rfl, rfl, rfl, hs, hC⟩
theorem robs_law (G) (A : T.Raider n X) : lazy (T.robber e account).ν (T.robs e account A (T.rows G)) (fun _ => none) =
    (pi fun c : Fin n × T.Cell => T.paintLaw (T.paint (T.rows G c.1) c.2 (T.start 0))).bind
      (T.aftermath e account (T.tamed e n) A (T.rows G)) := by
  let M := T.tamed e n
  have := lazy_early (both (T.sides e M) fun _ => unif Node) (fun w : Fin n × T.Cell × ℕ × ℕ => T.paintLaw (.inr w.2.2))
    (T.brush (T.rows G)) (fun c c' w a b => by
      have k (c : Fin n × T.Cell) (h : T.brush (T.rows G) c = .inr w) : c = (w.1, w.2.1) := by
        rw [brush] at h; cases p : T.paint (T.rows G c.1) c.2 (T.start 0) <;> rw [p] at h <;> cases h; rfl
      exact (k c a).trans (k c' b).symm)
    ((T.informed e M (T.celled e account M) (T.rows G)).raid account A)
  rw [Way.raid_via] at this
  rw [robs_eq]
  refine (congrArg (lazy · _ _) (funext fun | .inl (.inl (.inl _)) | .inl (.inl (.inr _)) | .inl (.inr _) | .inr _ => rfl)).trans
    (this.trans ?_)
  congr 1
  · refine congrArg pi (funext fun c => ?_)
    rw [brush]; cases T.paint _ _ _ <;> rfl
  · exact funext fun G' => by rw [Way.raid_via]; rfl
theorem raid_close (A : T.Raider n X) : |(rom X).Pr (((T.chains e n).game fun _ => unif Node).run ((T.raidLayer e account).run A) ()) -
    (T.robber e account).ideal T A| ≤ n * T.slots * T.slip := by
  have a : (Env.random (T.robber e account).ν).law (((T.robber e account).game T).run A ()) = (each n fun _ => T.lottery).bind fun L =>
      lazy (T.robber e account).ν (T.robs e account A L) fun _ => none := by
    rw [Env.law_random]
    refine congrArg (PMF.bind _) (funext fun L => congrArg (lazy _ · _) ?_)
    show ((fun y => (y.1, y.2, ([] : List (Fin n)))) <$> ((fun y => (y.1, y.2, [], L, fun _ _ => 0)) <$> (T.robber e account).start)) >>=
      (fun y => (A y.1).serve ((T.robber e account).game T).host y.2 >>= fun r => pure r.1) = _
    refine (congrArg (· >>= _) (map_twice ..)).trans ((bind_map_left (m := Prog _ (T.SideV e (T.tamed e n))) ..).trans ?_)
    exact congrArg _ (funext fun y => bind_pure_comp ..)
  unfold Robbed.ideal Env.Pr
  rw [a, T.prey_eq e account, rows_joint]
  simp only [← robs_law]
  refine (abs_apply_sub_le ..).trans ?_
  rw [← comp_def (fun L => lazy (T.robber e account).ν (T.robs e account A L) fun _ => none) T.rows, ← PMF.bind_map, rows_law]
  refine (statDist_bind_left ..).trans ((statDist_each ..).trans ?_)
  have := T.cells_close
  rw [cells_law] at this
  exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ => this).trans (by simp [mul_assoc])
end Terms
theorem raided : Raided := fun X T n e account => by
  intro δ
  have c := Secrecy.chain X Draw e T.shape n true δ le_rfl
  refine ⟨fun x s hx => ?_, fun A q d h u => ⟨T.raid_plays e account u, ?_⟩⟩
  · rcases x with x | x
    swap; · cases hx
    obtain ⟨f, a, b⟩ := T.sim_still e account (T.tamed e n) (fun x s hx => by
      rcases x with x | _ | _ | p
      rotate_left
      · cases hx
      · cases hx
      · exact p.elim
      obtain ⟨f, a, b⟩ := c.still (.inl x) s rfl
      exact ⟨f, a, (congrArg (_ <$> ·) (T.under_same e ..)).trans b⟩) (.inl x) s.1 rfl
    exact ⟨f, a, (congrArg (_ <$> ·) b).trans (map_twice ..)⟩
  · have r : (T.prey e n).real (rom X) ((T.raidLayer e account).run A) = T.raided e account A :=
      congrArg (rom X).Pr (T.raid_eq e account A)
    have k := (c.ideal _ q d h (T.raid_plays e account u)).1.1
    have := T.raid_close e account A
    rw [← r]
    refine (abs_sub_le _ _ _).trans ((add_le_add k this).trans_eq ?_)
    simp only [Terms.shape]; generalize (2 : ℝ) ^ 257 = K; ring
theorem raidedPage : RaidedPage := fun T hT X n e account hn A q d h u => by
  have sl := (page.2 T hT).1.le
  have hk : 2 ^ T.h * (T.shape.L + 2) + 1 ≤ 2 ^ 15 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl <;> decide
  have hk : (2 : ℝ) ^ T.h * (T.shape.L + 2) + 1 ≤ 2 ^ 15 := by exact_mod_cast hk
  have hn : (n : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hn
  have hL : (2 : ℝ) ^ T.h * T.shape.L ≤ 2 ^ 15 := by nlinarith [show (0 : ℝ) < 2 ^ T.h by positivity]
  refine ((raided X T n e account).2 A q d h u).2.trans ?_
  have hδ : n * 2 ^ T.h * T.shape.L / (2 : ℝ) ^ 256 ≤ (1 / 2 ^ 64) ^ 2 :=
    calc _ = n * (2 ^ T.h * T.shape.L) / (2 : ℝ) ^ 256 := by ring
      _ ≤ 2 ^ 40 * 2 ^ 15 / 2 ^ 256 := by gcongr
      _ ≤ _ := by norm_num
  have a : ((n : ℝ) * (2 ^ T.h * (T.shape.L + 2) + 1)) ^ 2 / 2 ^ 257 ≤ (2 ^ 40 * 2 ^ 15) ^ 2 / 2 ^ 257 := by gcongr
  have b : n * T.slots * T.slip ≤ 2 ^ 40 * 2 ^ (-193 : ℤ) := by
    rw [mul_assoc]; exact mul_le_mul hn sl (mul_nonneg (Nat.cast_nonneg _) T.slip_nonneg) (by positivity)
  have c : √(q * d * (n * 2 ^ T.h * T.shape.L / (2 : ℝ) ^ 256)) ≤ √(q * d : ℝ) * (1 / 2 ^ 64) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 2 ^ 64 by positivity), ← Real.sqrt_mul (by positivity)]; gcongr
  have f : h * (n * 2 ^ T.h * T.shape.L / (2 : ℝ) ^ 256) ≤ h * (1 / 2 ^ 64) ^ 2 := by gcongr
  have g : ((2 : ℝ) ^ 40 * 2 ^ 15) ^ 2 / 2 ^ 257 + 2 ^ 40 * 2 ^ (-193 : ℤ) ≤ 2 ^ (-140 : ℤ) := by
    rw [show (2 : ℝ) ^ 257 = 2 ^ 256 * 2 from pow_succ ..]; norm_num
  calc _ ≤ 2 * (√(q * d : ℝ) * (1 / 2 ^ 64)) + h * (1 / 2 ^ 64) ^ 2 + (_ + _) := by
        rw [← add_assoc]; exact add_le_add (add_le_add (add_le_add (by gcongr) f) a) b
    _ ≤ 2 * (√(q * d : ℝ) * (1 / 2 ^ 64)) + h * (1 / 2 ^ 64) ^ 2 + 2 ^ (-140 : ℤ) := add_le_add_right g _
    _ = _ := by ring
end Vrf.Hash.Lottery
