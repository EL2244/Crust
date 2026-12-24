import RerandomisableKeys.Extraction
import Games.Layer.Tape
import Games.Layer.Once
import Games.Layer.Rolls
/-! Note 000012 (lattice signatures with shifted keys): the game of trials contains EUF-CMA under the random oracle. -/
open Sylvanite ENNReal EitherOrderSigning DecisionTreeGames Classical
noncomputable section
namespace Games.N000012.Trials
variable {Sg : Sig} {n : ℕ} (label : Fin n × Sg.Mu → Sg.Kl) (reply : Sg.O → Option (Sg.Wc × Sg.X)) (V : Sg.Y → Sg.Wc → Sg.X → Sg.Ct → Prop) (L : ℕ)

/-- The signer makes trials until one gives a signature, `L` at most. -/
def loop (k : Sg.Sk) (m : Fin n × Sg.Mu) : ℕ → Comp Sg.Pt (fun _ => Sg.Ct) (Option (Sg.Wc × Sg.X))
  | 0 => .pure none
  | j + 1 => .sample (PMF.uniformOfFintype Sg.Nn) fun y => .query (m.2, Sg.pt (label m) (Sg.f (Sg.sk k)) y) fun c =>
      (reply (Sg.run (label m) k c y)).elim (loop k m j) fun s => .pure (some s)

/-- The scheme for `n` keys. `label` gives what a request fixes, `reply` reads a signature off a trial, and `V` is the verifier's test. -/
def scheme : Scheme Sg.Pt (fun _ => Sg.Ct) (Fin n × Sg.Mu) (Fin n → Sg.Y) (Fin n → Sg.Sk) (Option (Sg.Wc × Sg.X)) where
  keygen := .sample (PMF.uniformOfFintype (Fin n → Sg.Sk)) fun s => .pure (fun i => Sg.f (Sg.sk (s i)), s)
  sign _ s m := loop label reply (s m.1) m L
  verify t m σ := σ.elim (.pure false) fun σ => .query (m.2, Sg.wp σ.1) fun c => .pure (decide (V (t m.1) σ.1 σ.2 c))

theorem scheme_rolls : (scheme label reply V L).Rolls := by
  refine ⟨.sample (.unif _) fun _ => .pure _, fun _ s m => ?_, fun _ _ σ => by cases σ; exacts [.pure _, .query _ fun _ => .pure _]⟩
  change Rolls (loop label reply _ m L)
  induction L with
  | zero => exact .pure _
  | succ j ih => exact .sample (.unif _) fun y => .query _ fun c => by cases reply _; exacts [ih, .pure _]

/-- The same loop, run by the adversary. -/
def tries (m : Fin n × Sg.Mu) (k : Option (Sg.Wc × Sg.X) → Adv Sg n) : ℕ → Adv Sg n
  | 0 => k none
  | j + 1 => .trial m.1 (label m) m.2 fun o => (reply o).elim (tries m k j) fun s => k (some s)

/-- A program whose coins are fixed as an adversary of the note; it outputs `σ₀` in place of `none`. -/
def adversary (σ₀ : Sg.Wc × Sg.X) : Dice (Sg.Pt ⊕ Fin n × Sg.Mu) (SumR (fun _ => Sg.Ct) fun _ => Option (Sg.Wc × Sg.X))
    ((Fin n × Sg.Mu) × Option (Sg.Wc × Sg.X)) → Adv Sg n
  | .pure o => .fin o.1.1 o.1.2 (o.2.getD σ₀).1 (o.2.getD σ₀).2
  | .unif _ k => adversary σ₀ (k 0)
  | .query (.inl x) k => .hash x fun c => adversary σ₀ (k c)
  | .query (.inr m) k => tries label reply m (fun s => adversary σ₀ (k s)) L

theorem adversary_le (σ₀) {c d} (h : Fix c d) {Q s R} (hQ : c.Cost hashes Q) (hs : c.Cost signs s) (hR : L * s ≤ R) :
    (adversary label reply L σ₀ d).Le Q R 0 := by
  induction h generalizing Q s R with
  | pure a => trivial
  | sample p k b d _ ih => exact ih (cost_sample.1 hQ b) (cost_sample.1 hs b) hR
  | query x k k' _ ih =>
    obtain ⟨a, hQ⟩ := cost_query.1 hQ; obtain ⟨b, hs⟩ := cost_query.1 hs
    obtain x | m := x
    · exact ⟨a, fun c => ih c (hQ c) (hs c) hR⟩
    · have (j R) (h : L * (s - 1) + j ≤ R) : (tries label reply m (fun s => adversary label reply L σ₀ (k' s)) j).Le Q R 0 := by
        induction j generalizing R with
        | zero => exact ih _ (hQ _) (hs _) h
        | succ j ih' => exact ⟨by omega, fun o => by beta_reduce; cases reply o; exacts [ih' (R - 1) (by omega), ih _ (hQ _) (hs _) (show L * (s - 1) ≤ R - 1 by omega)]⟩
      exact this _ _ (by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ s from b)]; exact hR)

/-- The chance of `true` from the table `T` on. -/
abbrev value (c : Comp Sg.Pt (fun _ => Sg.Ct) Bool) (T : Log Sg.Pt fun _ => Sg.Ct) : ℝ := ((c.run (ro (unif _)) T).map Prod.fst true).toReal

theorem bind_le_avg {α} [Fintype α] [Nonempty α] {p : α → PMF Bool} {f : α → ℝ} (h : ∀ a, (p a true).toReal ≤ f a) :
    ((PMF.uniformOfFintype α).bind p true).toReal ≤ avg f := by
  rw [avg, PMF.bind_apply, tsum_fintype, toReal_sum fun _ _ => mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), Finset.sum_div]
  exact Finset.sum_le_sum fun a _ => by simpa [div_eq_inv_mul] using mul_le_mul_of_nonneg_left (h a) (inv_nonneg.2 (Nat.cast_nonneg _))

theorem query_le {τ : Sg.Pt → Option (Sg.Ct × Option (Fin n))} {T} (h : ∀ x, (τ x).map Prod.fst = T.get x) (x tag) {k K}
    (hk : ∀ v τ T, (∀ x, (τ x).map Prod.fst = T.get x) → value (k v.1) T ≤ K v τ) : value (.query x k) T ≤ look τ x (·, tag) K := by
  have e := h x
  simp only [value, Comp.run, PMF.map_bind, ro, look, ← e]
  cases τ x with
  | some v => simpa only [Option.map_some, PMF.pure_bind] using hk v τ T h
  | none =>
    simp only [Option.map_none, PMF.bind_map]
    exact bind_le_avg fun c => hk (c, tag) _ _ fun y => by rw [get_cons]; by_cases e : y = x <;> simp [e, h]

variable {V} (hV : ∀ t w v c, V t w v c → Sol t w v c)
include hV

theorem value_le {fresh : List _ → _ → Bool} (hf : ∀ l o, fresh l o → o.1 ∉ l.map Prod.fst) (σ₀) (s : Fin n → Sg.Sk) {c d} (h : Fix c d) (l) (σ : St Sg n) (T) (e : ∀ x, (σ.τ x).map Prod.fst = T.get x) (o : σ.opened = [])
    (sub : ∀ m ∈ σ.called, m ∈ l.map Prod.fst) : let X := scheme label reply V L; let t := fun i => Sg.f (Sg.sk (s i))
    value (((dice d).sim (X.signer t s) l).bind fun o => (X.verify t o.1.1 o.1.2).bind fun v => .pure (fresh o.2 o.1 && v)) T ≤
      real s (fun _ _ _ => 1) (adversary label reply L σ₀ d) σ := by
  intro X t
  induction h generalizing l σ T with
  | sample p k b d _ ih => exact ih l σ T e o sub
  | pure a =>
    have pos (p) : 0 ≤ ind p * 1 := by unfold ind; split <;> simp
    obtain ⟨m, _ | y⟩ := a
    · refine le_trans (b := 0) (by simp [X, scheme, value, dice, Comp.sim, Comp.bind, Comp.run, PMF.pure_map]) ?_
      simp only [adversary, real, look]; split
      exacts [pos _, div_nonneg (Finset.sum_nonneg fun _ _ => pos _) (Nat.cast_nonneg _)]
    · refine query_le e _ _ fun v _ _ _ => ?_
      by_cases w : fresh l (m, some y) ∧ V (t m.1) y.1 y.2 v.1
      · rw [ind, if_pos ⟨by simp [o], mt (sub _) (hf _ _ w.1), hV _ _ _ _ w.2⟩, one_mul]
        exact toReal_le_of_le_ofReal zero_le_one ((PMF.coe_le_one ..).trans_eq ofReal_one.symm)
      · exact le_trans (by simp [value, Comp.bind, Comp.run, PMF.pure_map, show (fresh l (m, some y) && decide (V (t m.1) y.1 y.2 v.1)) = false by simpa using w]) (pos _)
  | query x k k' _ ih =>
    obtain x | m := x
    · exact query_le e _ _ fun v τ T e => ih _ l { σ with τ } T e o sub
    · simp only [dice, Comp.sim, Scheme.signer, bind_assoc, adversary]
      replace sub : ∀ x ∈ σ.called, x = m ∨ x ∈ l.map Prod.fst := fun x h => .inr (sub x h)
      change value ((loop label reply (s m.1) m L).bind _) T ≤ _
      have step (j) (σ : St Sg n) (T) (e : ∀ x, (σ.τ x).map Prod.fst = T.get x) (o : σ.opened = []) (sub : ∀ x ∈ σ.called, x = m ∨ x ∈ l.map Prod.fst) :
          value ((loop label reply (s m.1) m j).bind fun y => ((dice (k' y)).sim (X.signer t s) ((m, y) :: l)).bind fun o =>
            (X.verify t o.1.1 o.1.2).bind fun v => .pure (fresh o.2 o.1 && v)) T ≤
            real s (fun _ _ _ => 1) (tries label reply m (fun y => adversary label reply L σ₀ (k' y)) j) σ := by
        induction j generalizing σ T with
        | zero => exact ih _ _ σ T e o fun x h => List.mem_cons.2 (sub x h)
        | succ j ih' =>
          change (PMF.map _ (PMF.bind _ _) true).toReal ≤ _
          rw [PMF.map_bind]
          refine bind_le_avg fun y => query_le e _ _ fun v τ T e => ?_
          have sub' : ∀ x ∈ (m.1, m.2) :: σ.called, x = m ∨ x ∈ l.map Prod.fst := List.forall_mem_cons.2 ⟨.inl rfl, sub⟩
          beta_reduce
          cases reply (Sg.run (label m) (s m.1) v.1 y)
          exacts [ih' _ T e o sub', ih _ _ _ T e o fun x h => List.mem_cons.2 (sub' x h)]
      exact step L σ T e o sub

/-- A forger with `Q` queries and `s` signing queries, its coins fixed, makes at most `L * s` trials, opens no key and wins at least as often. -/
theorem contains (σ₀) (A : Forger Sg.Pt (fun _ => Sg.Ct) (Fin n × Sg.Mu) (Fin n → Sg.Y) _) {Q s} (hQ : ∀ t, (A t).Cost hashes Q) (hs : ∀ t, (A t).Cost signs s) : ∃ d : _ → _, Fixes A d ∧
    let B := fun t => adversary label reply L σ₀ (d t)
    (∀ t, (B t).Le Q (L * s) 0) ∧ (rom (unif _) ((scheme label reply V L).euf A) true).toReal ≤ gameT B := by
  obtain ⟨d, hd, le⟩ := (scheme label reply V L).exists_fixes (unif _) _ A
  refine ⟨d, hd, fun t => adversary_le label reply L σ₀ (hd.1 t) (hQ t) (hs t) le_rfl, (toReal_mono (PMF.apply_ne_top _ _) le).trans ?_⟩
  have e (X : Scheme Sg.Pt (fun _ => Sg.Ct) (Fin n × Sg.Mu) _ _ (Option (Sg.Wc × Sg.X))) (f B) (h : X.keygen = (scheme label reply V L).keygen) : rom (unif _) (X.forge f B) =
      (PMF.uniformOfFintype (Fin n → Sg.Sk)).bind fun s => let t := fun i => Sg.f (Sg.sk (s i))
        ((((B t).sim (X.signer t s) []).bind fun o => (X.verify t o.1.1 o.1.2).bind fun v => .pure (f o.2 o.1 && v)).run (ro (unif _)) []).map Prod.fst := by
    rw [rom, Scheme.forge, h]; exact PMF.map_bind ..
  rw [e _ _ _ rfl, gameT]
  refine bind_le_avg fun s => ?_
  have := value_le label reply L hV (fresh := fun l o => decide (o.1 ∉ l.map Prod.fst)) (fun _ _ => of_decide_eq_true) σ₀ s
    (hd.1 fun i => Sg.f (Sg.sk (s i))) [] St.init [] (fun _ => rfl) rfl nofun
  dsimp only at this ⊢
  convert this

/-- The note's bound, for the reductions that run the forger with its coins fixed. -/
theorem bound {ι} [Fintype ι] (par : Sg.C → Sg.Ct) (hp : ∀ c w h, Sg.sib c w = some h → par h = c) (hr : ∀ w w', Sg.wp w = Sg.wp w' → Sg.rep w = Sg.rep w')
    (e : Fin3 Sg (Sg.Wc × Sg.X) → ι → ℝ) {β : ℝ} (β0 : 0 < β) (hb : ∀ t0 u, ST t0 u.1 u.2.1 u.2.2 → ∑ i, e u i ^ 2 ≤ β ^ 2)
    (σ₀) (A : Forger Sg.Pt (fun _ => Sg.Ct) (Fin n × Sg.Mu) (Fin n → Sg.Y) _) {Q s} (hQ : ∀ t, (A t).Cost hashes Q) (hs : ∀ t, (A t).Cost signs s) : ∃ d : _ → _, Fixes A d ∧
      let B := fun t => adversary label reply L σ₀ (d t); let R := L * s
      ∀ eSIS eKey : ℝ, avg (fun ω : Tape Sg n 0 × Sg.Y => (solver B 0 ω.1 ω.2).fork (Ker e (1.458 * β) ω.2) (fun _ => none) 0) ≤ eSIS →
        (∀ k c, |advKey (test B 0 k c)| ≤ eKey) → (rom (unif _) ((scheme label reply V L).euf A) true).toReal ≤
          Sg.γ ^ R * (Real.exp 1 * 2 * (17 * (Q + R + 2 : ℕ) / Fintype.card Sg.Ct + √(17 * (Q + R + 2 : ℕ) * eSIS) +
            (1 + Fintype.card Sg.Rj) * R * (Q + R + 1) * Sg.p) + 2 * Real.exp 1 * n * eKey) := by
  obtain ⟨d, hd, b, le⟩ := contains label reply L hV σ₀ A hQ hs
  exact ⟨d, hd, fun _ _ si ky => le.trans (by simpa using forge_bound par hp hr e β0 hb n Q _ 0 _ b _ _ si ky)⟩

end Games.N000012.Trials
