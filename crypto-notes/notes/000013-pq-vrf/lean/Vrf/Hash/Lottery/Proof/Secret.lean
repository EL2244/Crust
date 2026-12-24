import Vrf.Hash.Lottery.Proof.Timely
import Vrf.Hash.Lottery.Proof.Joint
/-! # Secrecy of the lottery from that of the chain trees -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Function Common.Prog Common.Subgaussian Quantum Quantum.Textbook Vrf.Core
theorem map_twice {Q α β γ : Type} {R : Q → Type} (f : β → γ) (g : α → β) (p : Prog Q R α) : f <$> g <$> p = (fun a => f (g a)) <$> p :=
  Law.bind_assoc ..
namespace Terms
variable {X : Type} (T : Terms) {n : ℕ} (e : Point Node Node Draw ↪ X) (account : Fin n → Node) (M : (T.trees e n).Sim)
/-- The way W, where the candidates are read from L. -/
def informed {Z V} (W : T.Way e M Z V) (L : Held n) : T.Way e M Z V := { W with cand := fun _ i t => pure ((L i).find? (·.slot = t)) }
/-- All acts open candidates of L in slots below u. -/
def Within (L : Held n) (u : Fin n → ℕ → ℕ) (l : T.Acts e n) : Prop :=
  ∀ a ∈ l, ∃ i c d, a = (.prove i (T.position (c.slot / T.window) c.spent, d) (), true) ∧ c ∈ L i ∧ c.slot < u i (T.chain c.slot)
variable {T e}
theorem Within.mono {L u u' l} (h : T.Within e L u l) (k : ∀ (i : Fin n) j, u i j ≤ u' i j) : T.Within e L u' l := fun a ha =>
  let ⟨i, c, d, x, y, z⟩ := h a ha; ⟨i, c, d, x, y, z.trans_le (k i _)⟩
theorem Within.cons {L : Held n} {u l i c β} (h : T.Within e L u l) (hc : c ∈ L i) (hu : c.slot < u i (T.chain c.slot)) :
    T.Within e L u ((T.opening e account β i c, true) :: l) := fun a ha =>
  (List.mem_cons.1 ha).elim (fun k => ⟨i, c, _, k, hc, hu⟩) (h a)
theorem Within.under {L : Held n} {u l} (h : T.Within e L u l) {x : T.En e (n := n)} (o : System.Opened l x) :
    ∃ c ∈ L x.1, c.slot < u x.1 (T.chain c.slot) ∧ T.Under c x.2.1 := by
  obtain ⟨l', s, ⟨l'', a, -⟩ | ⟨y, a, b, k⟩⟩ := o
  · obtain ⟨i, c, d, q, -⟩ := h _ (s.subset (a.subset List.mem_cons_self)); cases q
  · obtain ⟨i, c, d, q, r⟩ := h _ (s.subset b)
    cases q
    exact ⟨c, r.1, r.2, k.elim (fun k => k ▸ ⟨rfl, le_rfl⟩) id⟩
variable (T e)
def rows (G : Fin n × T.Cell → Node) : Held n := fun i => T.onCells (fun z => G (i, z)) (T.start 0)
theorem of_find {L : List Candidate} {t c} (h : L.find? (·.slot = t) = some c) : c ∈ L ∧ c.slot = t :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
theorem lt_of_due {l} {t : Fin T.slots} (h : T.Due l t) : t.val < l.length * T.epoch := (Nat.div_lt_iff_lt_mul T.epoch_pos).1 h
/-- The way once the cells G are drawn. -/
def drawn (G : Fin n × T.Cell → Node) := (T.celled e account M).via (fun _ => fix G) fun w => ((T.celled e account M).side w).via (fix G)
theorem cand_drawn (G) {b : T.Marks e (n := n)} (hb : ∀ k u, b[k]? = some u → T.Within e (T.rows G) (fun _ _ => k * T.epoch) u.2)
    (i) {t : Fin T.slots} (h : T.Due (b.map Prod.fst) t) : (T.drawn e account M G).cand b i t = pure ((T.rows G i).find? (·.slot = t.val)) := by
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
      obtain ⟨c, c1, c2, c3⟩ := (hb _ _ (List.getElem?_eq_getElem lt)).under o
      have r := r0.trans T r
      exact (T.past_of_reach c1 r (c2.trans_le (Nat.div_mul_le_self ..))).not_under T (T.mem_small T.places.1 c1)
        ⟨l1, r.good T T.places.1⟩ c3
    show Prog.via _ (shift _ _ >>= _) = _
    rw [shift, label, if_pos tm]; rfl
  rw [a, candidate, schedule, T.run_pure (skip := fun s => T.gap (G (i, T.cell false s))) (value := fun s => G (i, T.cell true s))
    fun s r l => ⟨by rw [key _ s r l, map_pure], key _ s r l⟩, map_pure, T.find_whole t.2, rows, onCells]
theorem drawn_informed (G) (A : T.Player n X) :
    (T.drawn e account M G).whole account A = (T.informed e M (T.drawn e account M G) (T.rows G)).whole account A := by
  unfold Way.whole
  refine congrArg _ (funext fun y => Eq.symm ?_)
  refine serve_inv id (fun s : T.St e M => T.Within e (T.rows G) (fun _ _ => s.2.2.length * T.epoch) s.2.1 ∧
    ∀ k u, s.2.2[k]? = some u → T.Within e (T.rows G) (fun _ _ => k * T.epoch) u.2) (fun x s hs => ?_) _ _ ⟨by simp [Within], by simp⟩
  simp only [id, Prod.mk.eta, id_map']
  rcases x with x | b | ⟨i, t⟩ | ⟨i, t, r⟩
  · exact ⟨rfl, leaves_map (fun _ => by exact hs) _⟩
  · refine ⟨rfl, hs.1.mono fun _ _ => by simp [Nat.add_mul], fun k u h => ?_⟩
    rcases Nat.lt_or_ge k s.2.2.length with c | c
    · exact hs.2 k u (by rwa [List.getElem?_append_left c] at h)
    · rw [List.getElem?_append_right c] at h
      obtain ⟨c', rfl⟩ := List.getElem?_eq_some_iff.1 h
      exact (by simpa using hs.1 : T.Within e _ _ _).mono fun _ _ => Nat.mul_le_mul_right _ c
  · simp only [Way.host]; split_ifs with d
    · rw [T.cand_drawn e account M G hs.2 i d]; exact ⟨rfl, hs⟩
    · exact ⟨rfl, hs⟩
  · simp only [Way.host]; split_ifs with d
    · rw [T.cand_drawn e account M G hs.2 i d]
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
/-- What follows once candidates and cells are drawn. -/
def sequel (A : T.Player n X) (L : Held n) (G : Fin n × T.Cell → Node) : PMF Prop :=
  lazy (both (T.sides e M) fun _ => unif Node) ((T.informed e M (T.drawn e account M G) L).whole account A) fun _ => none
theorem trees_eq (hM : T.Total e M) (A : T.Player n X) : (rom X).law ((M.game fun _ => unif Node).run ((T.layer e account).run A) ()) =
    (pi fun _ => unif Node).bind fun G => T.sequel e account M A (T.rows G) G := by
  rw [T.ideal_plain e account M hM, plain_celled]
  have := lazy_early (both (T.sides e M) fun _ => unif Node) (fun _ : Fin n × T.Cell => unif Node) .inr
    (fun _ _ _ a b => Sum.inr_injective (a.trans b.symm)) ((T.celled e account M).whole account A)
  rw [show fill Sum.inr = call from funext fun | .inl _ => rfl | .inr _ => rfl, via_self] at this
  exact this.trans (congrArg _ (funext fun G => by rw [Way.whole_via, ← drawn, drawn_informed, sequel]))

/-! ## The simulator's side -/
def brush (L : Held n) (c : Fin n × T.Cell) : Node ⊕ Fin n × T.Cell × ℕ × ℕ := (T.paint (L c.1) c.2 (T.start 0)).map id fun u => (c.1, c.2, u)
def brushed (L : Held n) := (T.informed e M (T.celled e account M) L).via (fun _ => fill (T.brush L))
  fun w => ((T.celled e account M).side w).via (fill (T.brush L))
theorem under_eq {α} (G) {u l} (h : T.Within e (T.rows G) u l) (b) (p : (T.trees e n).Reads M.V α) :
    T.under e account M l b (T.below (T.rows G) u) p = (T.brushed e account M (T.rows G)).reads b l p := by
  unfold under Way.reads
  congr 1; funext z
  rcases z with w | x
  · rfl
  · dsimp only; split_ifs with o k
    · obtain ⟨c, c1, c2, c3⟩ := h.under o
      show _ = some <$> Prog.via _ (shift _ _ >>= _)
      rw [shift, label, if_pos k, below, rows, onCells, T.paint_chain c1 (fun c' a b => decide_eq_true (a ▸ b.trans_lt c2)) c3]
      show _ = some <$> (fill (T.brush _) (.inr _) >>= _)
      rw [fill, brush, rows, onCells]
      cases T.paint _ _ _ <;> rfl
    · show _ = some <$> Prog.via _ (shift _ _ >>= _)
      rw [shift, label, if_neg k]; rfl
    · rfl
def play (A : T.Player n X) (L : Held n) : Prog _ (T.SideV e M) Prop := (T.sim e account M).start >>= fun y =>
  Prod.fst <$> (A y.1).serve ((T.sim e account M).game T).host (y.2, [], L, fun _ _ => 0)
theorem play_eq (G) (A : T.Player n X) : T.play e account M A (T.rows G) = (T.brushed e account M (T.rows G)).whole account A := by
  refine (bind_map_left ..).trans ?_
  rw [show (fun _ => []) = T.below (T.rows G) fun _ _ => 0 from funext fun i => by simp [below],
    T.under_eq e account M G (by simp [Within])]
  refine congrArg _ (funext fun y => ?_)
  refine serve_inv (fun s : T.St e M × List Node × Held n × (Fin n → ℕ → ℕ) => s.1) (fun s => s.2.1 = s.1.2.2.map Prod.fst ∧
    s.2.2.1 = T.rows G ∧ T.Within e (T.rows G) s.2.2.2 s.1.2.1) (fun x s hs => ?_) _ _ ⟨rfl, rfl, by simp [Within]⟩
  obtain ⟨s, _, _, u⟩ := s
  dsimp only at hs
  obtain ⟨rfl, rfl, hs⟩ := hs
  rcases x with x | b | ⟨i, t⟩ | ⟨i, t, r⟩
  · simp only [Sim.game, sim, Way.host, T.under_eq e account M G hs, Functor.map_map]
    exact ⟨trivial, leaves_map (fun _ => by exact ⟨rfl, rfl, hs⟩) _⟩
  · exact ⟨rfl, by simp [sim], rfl, hs⟩
  · simp only [Sim.game, Way.host]; split_ifs <;> exact ⟨rfl, rfl, rfl, hs⟩
  · simp only [Sim.game, Way.host, brushed, Way.via, informed, via_pure, pure_bind]
    cases f : (T.rows G i).find? (·.slot = t.val) with
    | none => exact ⟨by split_ifs <;> rfl, rfl, rfl, hs⟩
    | some c =>
      dsimp only
      by_cases d : T.Due (s.2.2.map Prod.fst) t <;> by_cases a : T.allows r ∧ T.admits r c.output <;>
        simp only [d, a, and_self, true_and, false_and, if_true, if_false]
      · have w := (hs.mono (u' := fun j k => if j = i ∧ k = T.chain t then max (u j k) (t + 1) else u j k) fun j k => by
          split_ifs <;> simp).cons account (β := known (s.2.2.map Prod.fst)) (of_find f).1 (by simp [(of_find f).2])
        simp only [sim, T.under_eq e account M G w, Functor.map_map]
        constructor
        · exact (map_twice ..).trans (map_twice ..)
        · exact map_twice .. ▸ leaves_map (fun _ => by exact ⟨rfl, rfl, w⟩) _
      all_goals exact ⟨rfl, rfl, rfl, hs⟩
theorem play_law (G) (A : T.Player n X) : lazy (T.sim e account M).ν (T.play e account M A (T.rows G)) (fun _ => none) =
    (pi fun c : Fin n × T.Cell => T.paintLaw (T.paint (T.rows G c.1) c.2 (T.start 0))).bind (T.sequel e account M A (T.rows G)) := by
  have := lazy_early (both (T.sides e M) fun _ => unif Node) (fun w : Fin n × T.Cell × ℕ × ℕ => T.paintLaw (.inr w.2.2))
    (T.brush (T.rows G)) (fun c c' w a b => by
      have k (c : Fin n × T.Cell) (h : T.brush (T.rows G) c = .inr w) : c = (w.1, w.2.1) := by
        rw [brush] at h; cases p : T.paint (T.rows G c.1) c.2 (T.start 0) <;> rw [p] at h <;> cases h; rfl
      exact (k c a).trans (k c' b).symm)
    ((T.informed e M (T.celled e account M) (T.rows G)).whole account A)
  rw [Way.whole_via] at this
  rw [play_eq]
  refine (congrArg (lazy · _ _) (funext fun | .inl (.inl (.inl _)) | .inl (.inl (.inr _)) | .inl (.inr _) | .inr _ => rfl)).trans
    (this.trans ?_)
  congr 1
  · refine congrArg pi (funext fun c => ?_)
    rw [brush]; cases T.paint _ _ _ <;> rfl
  · exact funext fun G' => by rw [Way.whole_via]; rfl
theorem pi_prod {ι κ β : Type} [Fintype ι] [Fintype κ] (P : ι × κ → PMF β) :
    pi P = (pi fun i => pi fun k => P (i, k)).map uncurry := by
  ext y
  rw [show uncurry = ⇑(Equiv.curry ι κ β).symm from rfl, map_equiv_apply]
  simp [pi_apply, Fintype.prod_prod_type]
theorem rows_law : (pi fun _ : Fin n × T.Cell => unif Node).map T.rows = each n fun _ => T.fresh ((unif Node).map T.gap) (T.start 0) := by
  rw [← pi_eq_each, ← cells_law, pi_map, pi_prod, PMF.map_comp, pi_unif]; rfl
theorem rows_joint {β} (Φ : Held n → (Fin n × T.Cell → Node) → PMF β) : ((pi fun _ => unif Node).bind fun G => Φ (T.rows G) G) =
    (pi fun _ : Fin n × T.Cell => unif Node).bind fun G =>
      (pi fun c : Fin n × T.Cell => T.paintLaw (T.paint (T.rows G c.1) c.2 (T.start 0))).bind (Φ (T.rows G)) := by
  have a := pi_map (fun _ : Fin n => unif (T.Cell → Node)) fun _ G => (G, T.onCells G (T.start 0))
  rw [T.joint_from (s := T.start 0) T.places.1, painted, pi_bind] at a
  simp only [pi_map] at a
  have b := PMF.bind_map (pi fun _ : Fin n × T.Cell => unif Node) T.rows fun L =>
    (pi fun c : Fin n × T.Cell => T.paintLaw (T.paint (L c.1) c.2 (T.start 0))).bind (Φ L)
  refine Eq.trans ?_ b
  have c := congrArg (PMF.bind · fun r => Φ (fun i => (r i).2) (uncurry fun i => (r i).1)) a
  simp only [PMF.bind_map, PMF.bind_bind] at c
  rw [rows_law, ← pi_eq_each, pi_prod, pi_unif, PMF.bind_map]
  refine Eq.trans c.symm (congrArg _ (funext fun L => ?_))
  rw [pi_prod fun c : Fin n × T.Cell => T.paintLaw (T.paint (L c.1) c.2 (T.start 0)), PMF.bind_map]; rfl
theorem ideal_close (hM : T.Total e M) (A : T.Player n X) :
    |(rom X).Pr ((M.game fun _ => unif Node).run ((T.layer e account).run A) ()) - (T.sim e account M).ideal T A| ≤ n * T.slots * T.slip := by
  have a : (Env.random (T.sim e account M).ν).law (((T.sim e account M).game T).run A ()) = (each n fun _ => T.lottery).bind fun L =>
      lazy (T.sim e account M).ν (T.play e account M A L) fun _ => none := by
    rw [Env.law_random]
    refine congrArg _ (funext fun L => congrArg (lazy _ · _) ?_)
    unfold play
    refine (bind_map_left (m := Prog _ (T.SideV e M)) ..).trans ?_
    exact congrArg _ (funext fun y => bind_pure_comp ..)
  unfold Sim.ideal Env.Pr
  rw [a, T.trees_eq e account M hM, rows_joint]
  simp only [← play_law]
  refine (abs_apply_sub_le ..).trans ?_
  rw [← comp_def (fun L => lazy (T.sim e account M).ν (T.play e account M A L) fun _ => none) T.rows, ← PMF.bind_map, rows_law]
  refine (statDist_bind_left ..).trans ((statDist_each ..).trans ?_)
  have := T.cells_close
  rw [cells_law] at this
  exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ => this).trans (by simp [mul_assoc])
end Terms
end Vrf.Hash.Lottery
