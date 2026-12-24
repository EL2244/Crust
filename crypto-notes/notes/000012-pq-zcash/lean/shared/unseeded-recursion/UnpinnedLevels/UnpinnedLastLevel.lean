import RecursiveVerifier.NamedTableLevels
/-! An UNPINNED last level: list levels with an outside point, then the message in the clear. Narrow (hiding or plain) and wide. The list step is that of the pinned shapes, cut after the row rounds. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP TowerProofs.HiddenFolds SeededPinCounts
variable {F K Q Msg Cell S α : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K] [CharP F 2] [CharP K 2] [Fintype Q]
local notation "ι" => algebraMap F K
namespace Pn
variable (P : Pn F K Q Msg Cell S)
variable (χ : Cell → Option K)
/-- P.ch = the coin of row rounds, χ = of the others. After the row rounds of table l: V = the folded column, A = the weight on the message; gives the later row coins and the last message -/
noncomputable def opu : List (Lw K Cell S) → Lw K Cell S → ℕ → (S → K) → (ℕ → K) → K → IOP Msg Cell S (List (List K) × Msg)
  | [], L, l, V, A, c => .send (3 * L.k + 1) fun h => ask L.qc L.ps l fun w cs => (sr P.dE χ L.m (c + ∑ j : Fin L.t, w.2 ^ (j.1 + 1) * V (cs j)) []).andThen fun o =>
      if o.2.1 = mle o.1 (trunc L.k (P.dE h)) * mle o.1 fun i => A i + ∑ j : Fin L.t, w.2 ^ (j.1 + 1) * xw (P.pK (L.ps w.1 j)) i then .ret ([], h) else .rej
  | L' :: r, L, l, V, A, c => .commit 0 <| (chal χ fun z => send 4 fun y => .ret (z, y)).andThen fun z => ask L.qc L.ps l fun w cs => (sr P.dE P.ch L'.R (c + w.2 * P.dE z.2 0 + ∑ j : Fin L.t, w.2 ^ (j.1 + 2) * V (cs j)) []).andThen fun o =>
      (opu r L' (l + 1) (fun s => mle o.1 (L'.dec s)) (fun i => mle o.1 fun ρ => let i := ρ + 2 ^ L'.R * i; A i + w.2 * xw z.1 i + ∑ j : Fin L.t, w.2 ^ (j.1 + 2) * xw (P.pK (L.ps w.1 j)) i) o.2.1).bind fun k => .ret (o.1 :: k.1, k.2)
noncomputable def ptu (L : Lw K Cell S) (u : Tab S) (V : S → K) (f : ℕ → K) : Finset (Fin L.n) := {x | ∃ c, u x = some c ∧ V c - ip L.m (xw (P.pK x)) f = 0}
/-- the message of dimension k under tree l - 1, read off h and the trees from l on -/
def Mu (T : List (Tab S)) (h : Msg) : List (Lw K Cell S) → ℕ → ℕ → List (List K) → (ℕ → K) → Prop
  | [], k, _, _, f => f = trunc k (P.dE h)
  | L :: r, _, l, rs, f => ∃ f' G, Mu T h r L.k (l + 1) rs.tail f' ∧ P.On L (T.getD l fun _ => none) (rs.headD []) f' G ∧ f = fun i => G (i % 2 ^ L.R) (i / 2 ^ L.R)
noncomputable def VU (r : List (Lw K Cell S)) (L : Lw K Cell S) (fr : Msg → IP Msg Cell ((ℕ → K) × K × List K)) : IOP Msg Cell S (Msg × List (List K) × Msg) := .send 8 fun x => .coin 0 fun _ => .commit 0 <| (fr x).andThen fun o =>
  (sr P.dE P.ch L.R o.2.1 []).andThen fun q => (P.opu χ r L 0 (fun s => mle q.1 (L.dec s)) (fun i => mle q.1 fun ρ => o.1 (i % 2 ^ (8 - L.R) + 2 ^ (8 - L.R) * (ρ + 2 ^ L.R * (i / 2 ^ (8 - L.R))))) q.2.1).bind fun k => .ret (x, q.1 :: k.1, k.2)
def DecU (r : List (Lw K Cell S)) (L : Lw K Cell S) (T : List (Tab S)) (o : List (List K) × Msg) (G : ℕ → ℕ → K) : Prop := ∃ f, P.Mu T o.2 r L.k 1 o.1.tail f ∧ P.On L (T.getD 0 fun _ => none) (o.1.headD []) f G
variable [Fintype Cell] (ε : ℝ)
def Chu : List (Lw K Cell S) → Lw K Cell S → Prop
  | [], L => QOk L.qc L.ps ε L.a
  | L' :: r, L => (L.k ≤ 2 ^ L.m ∧ 0 < L.a) ∧ (∃ μ, 0 ≤ μ ∧ (∀ I : Finset (Fin L.n), #I < L.a → (pr fun w => ∀ j, L.ps w j ∈ I) ≤ μ) ∧ Draw ε (μ + L'.L * ((L.t + 1 : ℕ) / Fintype.card K)) L.qc) ∧
      L.k = 2 ^ L'.R * L'.k ∧ L.m = L'.R + L'.m ∧ Draw ε (L'.L * (L'.L * (2 ^ L.m / Fintype.card K))) χ ∧ P.Lv ε L' ∧ Chu r L'
variable {P χ ε} {L : Lw K Cell S}
theorem Mu.one {T h} : ∀ r (L : Lw K Cell S) k l rs f f', P.Chu χ ε r L → P.Mu T h r k l rs f → P.Mu T h r k l rs f' → f = f'
  | [], _, _, _, _, _, _, _, a, b => a.trans b.symm
  | L :: r, _, _, _, _, _, _, c, ⟨_, _, a, p, e⟩, ⟨_, _, b, q, e'⟩ => by cases Mu.one r L _ _ _ _ _ c.2.2.2.2.2.2 a b; rw [e, e', p.one c.2.2.2.2.2.1 q]
theorem DecU.one {r T o G G'} (v : P.Lv ε L) (c : P.Chu χ ε r L) (a : P.DecU r L T o G) (b : P.DecU r L T o G') : G = G' := by obtain ⟨_, a, p⟩ := a; obtain ⟨_, b, q⟩ := b; cases Mu.one r L _ _ _ _ _ c a b; exact p.one v q
variable (e0 : 0 ≤ ε) (d2 : Draw ε (2 / Fintype.card K) χ)
include e0 d2
theorem opu_safe : ∀ r (L : Lw K Cell S) {T l V A c} {u : Tab S} {Ψ : Finset (Fin L.n) → Prop}, P.Chu χ ε r L → T.length = l → (∀ f, Sup L.k f → c = ip L.m A f → L.a ≤ #(P.ptu L u V f) → Ψ (P.ptu L u V f)) →
    (P.opu χ r L l V A c).Safe ε (fun U o => ∃ f, P.Mu U o.2 r L.k (l + 1) o.1 f ∧ L.a ≤ #(P.ptu L u V f) ∧ Ψ (P.ptu L u V f)) (T ++ [u])
  | [], L, T, l, V, A, c, u, Ψ, q, hT, x => fun h => by
    by_cases v : L.a ≤ #(P.ptu L u V (trunc L.k (P.dE h))) ∧ Ψ (P.ptu L u V (trunc L.k (P.dE h)))
    · exact ask_true e0 fun _ _ => (safe_true (φ := fun _ => True) e0 _ fun _ => trivial).andThen fun _ _ => by split; exacts [⟨_, rfl, v⟩, trivial]
    refine ask_safe q (u := u) (by simp [← hT]) (c - ip L.m A (trunc L.k (P.dE h))) (fun x c => V c - ip L.m (xw (P.pK x)) (trunc L.k (P.dE h))) (or_iff_not_imp_left.2 fun z => not_le.1 fun y =>
      v ⟨y, x _ (fun _ m => if_neg (not_lt.2 m)) (sub_eq_zero.1 (not_not.1 z)) y⟩) fun w cs n => (sr_safe P.dE d2 {()} 0 0 _ (fun _ => trunc L.k (P.dE h)) (fun _ i => A i + ∑ j : Fin L.t, w.2 ^ (j.1 + 1) * xw (P.pK (L.ps w.1 j)) i) 0 _ _ fun e => n ?_).andThen fun o y => ?_
    · simp only [pdot_zero, zero_add, sum_singleton, ip, mul_comm (trunc _ _ _), add_mul _ (∑ _, _), sum_add_distrib, sum_mul, mul_assoc] at e; rw [sum_comm] at e
      simp only [ip, mul_sub, sum_sub_distrib, mul_sum]; linear_combination e
    · rw [if_neg (by simpa [pdot_zero, ip, mle] using y.2)]; trivial
  | L' :: r, L, T, l, V, A, c0, u, Ψ, ⟨a, ⟨μ, μ0, hq, hd⟩, k, m, dr, lv, ch⟩, hT, x => fun u' => by
    obtain ⟨J0, p0, p2⟩ := list lv.1 lv.2.2.1 (2 ^ L'.R) fun x => (u' x).map L'.dec
    let fl := fun (f : ℕ → ℕ → K) i => f (i % 2 ^ L'.R) (i / 2 ^ L'.R)
    obtain ⟨J, p1, p3⟩ : ∃ J : Finset (ℕ → ℕ → K), #J ≤ L'.L ∧ ∀ g, g ∈ J ↔ g ∈ J0 ∧ ¬ (L.a ≤ #(P.ptu L u V (fl g)) ∧ Ψ (P.ptu L u V (fl g))) := ⟨J0.filter _, (card_filter_le _ _).trans p0, fun _ => mem_filter⟩
    have s : ∀ g ∈ J, Sup L.k (fl g) := fun g v i t => ((p2 g).1 ((p3 g).1 v).1).1 _ _ (.inr ((Nat.le_div_iff_mul_le (by positivity)).2 (by rwa [mul_comm, ← k])))
    refine (safe_andThen _ _).2 (safe_chal dr (fun z => ∃ g ∈ J, ∃ g' ∈ J, fl g ≠ fl g' ∧ ip L.m (xw z) (fl g) = ip L.m (xw z) (fl g')) (pr_fin J (by positivity) p1 fun g v => pr_fin J (by positivity) p1 fun g' v' => ?_) fun z n y => ?_)
    · by_cases j : fl g = fl g'; rw [pr_false fun _ z => z.1 j]; positivity
      refine le_trans (pr_mono fun z e => ?_) ((poly_pr (P := cmb XP (2 ^ L.m) (fl g) - cmb XP (2 ^ L.m) (fl g')) (natDegree_le_of_degree_le (deg_sub_lt (cmb_deg XP_mon _ _) (cmb_deg XP_mon _ _)).le) (sub_ne_zero.2 fun e => j (funext fun i => ?_))).trans (by simp))
      · rw [eval_sub, cmb_ev, cmb_ev]; exact sub_eq_zero.2 e.2
      · have := a.1; by_cases t : i < 2 ^ L.m; exacts [cmb_eq e i t, by rw [s g v i (by omega), s g' v' i (by omega)]]
    let E := fun g (x : Fin L.n) c => V c - ip L.m (xw (P.pK x)) (fl g)
    let G := fun g (w : Fin L.t → Fin L.d) (cs : Fin L.t → S) (γ : K) => c0 - ip L.m A (fl g) + γ * (P.dE y 0 - ip L.m (xw z) (fl g)) + ∑ j : Fin L.t, γ ^ (j.1 + 2) * E g (L.ps w j) (cs j)
    obtain ⟨I, hI, i⟩ : ∃ I : Finset (Fin L.n), #I < L.a ∧ ∀ g ∈ J, c0 = ip L.m A (fl g) → P.dE y 0 = ip L.m (xw z) (fl g) → ∀ (x : Fin L.n) c, u x = some c → E g x c = 0 → x ∈ I := by
      by_cases b : ∃ g ∈ J, c0 = ip L.m A (fl g) ∧ P.dE y 0 = ip L.m (xw z) (fl g); swap; exact ⟨∅, a.2, fun g v e e' => (b ⟨g, v, e, e'⟩).elim⟩
      obtain ⟨g, v, e, e'⟩ := b
      exact ⟨P.ptu L u V (fl g), not_le.1 fun y => ((p3 g).1 v).2 ⟨y, x _ (s g v) e y⟩, fun g' v' _ t x c b d => mem_filter.2 ⟨mem_univ _, c, b, by rwa [show fl g = fl g' from by_contra fun j => n ⟨g, v, g', v', j, e'.symm.trans t⟩]⟩⟩
    let Φ := fun I => ∃ g, I ⊆ ag P.pK L'.n L'.k (2 ^ L'.R) (fun x => (u' x).map L'.dec) g ∧ g ∈ J0 ∧ g ∉ J
    have an : ∀ I I', I ⊆ I' → Φ I' → Φ I := fun _ _ s ⟨g, t, v⟩ => ⟨g, s.trans t, v⟩
    refine (safe_andThen _ _).2 (safe_chal hd (fun w => ∃ cs : Fin L.t → S, (∀ j, u (L.ps w.1 j) = some (cs j)) ∧ ∃ g ∈ J, G g w.1 cs w.2 = 0) ((pr_prod2 (by positivity) fun w b => ?_).trans (add_le_add (hq I hI) le_rfl))
      fun w b => readF_safe _ _ _ fun cs t => (lvwK (Ψ := Φ) lv an _ _ (fun i ρ => let i := ρ + 2 ^ L'.R * i; A i + w.2 * xw z i + ∑ j : Fin L.t, w.2 ^ (j.1 + 2) * xw (P.pK (L.ps w.1 j)) i) _ _ fun g v e => ⟨g, Subset.rfl, (p2 g).2 v, fun j => b ⟨cs, by simpa [← hT] using t, g, j, ?e⟩⟩).andThen fun o x => (IOP.safe_bind ..).2 (IOP.Safe.mono le_rfl ?d (opu_safe r L' (Ψ := Φ) ch (by simp [hT]) fun _ => fewK lv an x)))
    · by_cases t : ∃ cs : Fin L.t → S, ∀ j, u (L.ps w j) = some (cs j); swap
      · rw [pr_false fun _ s => t (s.imp fun _ a => a.1)]; positivity
      obtain ⟨cs, t⟩ := t
      refine le_trans (pr_mono fun γ e => ?_) (pr_fin (p := fun g γ => G g w cs γ = 0) J (by positivity) p1 fun g v => le_trans (pr_mono fun γ e => ?_) (pow_pr (L.t + 1) (fun i => if i = 0 then c0 - ip L.m A (fl g) else
        if i = 1 then P.dE y 0 - ip L.m (xw z) (fl g) else if h : i - 2 < L.t then E g (L.ps w ⟨_, h⟩) (cs ⟨_, h⟩) else 0) ?_))
      · obtain ⟨cs', s, e⟩ := e
        obtain rfl : cs' = cs := funext fun j => Option.some.inj ((s j).symm.trans (t j)); exact e
      · rw [sum_range_succ', sum_range_succ', sum_range, ← e]; simp [G]; ring
      · by_contra s; push Not at s
        exact b fun j => i g v (by simpa [sub_eq_zero] using s 0) (by simpa [sub_eq_zero] using s 1) _ _ (t j) (by simpa using s (j + 2) (by omega))
    case d =>
      rintro _ q ⟨U, rfl⟩ ⟨f, f1, f2, g, g1, g2, g3⟩
      exact ⟨fl g, ⟨f, g, f1, by rw [show (T ++ [u] ++ [u'] ++ U).getD (l + 1) (fun _ => none) = u' by simp [← hT]]; exact ⟨(p2 g).1 g2, f2, g1⟩, rfl⟩, not_not.1 fun z => g3 ((p3 g).2 ⟨g2, z⟩)⟩
    · have : ∀ B : ℕ → K, ∑ i ∈ range (2 ^ L'.m), ip L'.R (fun ρ => B (ρ + 2 ^ L'.R * i)) (g · i) = ip L.m B (fl g) := fun B => by
        rw [m, ip, pow_add, sum_split]; exact sum_congr rfl fun i _ => sum_congr rfl fun ρ v => by simp only [fl, dm (mem_range.1 v)]
      rw [this fun i => A i + w.2 * xw z i + ∑ j : Fin L.t, w.2 ^ (j.1 + 2) * xw (P.pK (L.ps w.1 j)) i] at e
      simp only [ip, add_mul, sum_add_distrib, sum_mul, mul_assoc] at e; rw [sum_comm] at e
      simp only [G, E, ip, mul_sub, sum_sub_distrib, mul_sum]; linear_combination e
/-- knowU: plain shapes over any front -/
theorem knowU {r δ nb fr} (v : P.Lv ε L) (ch : P.Chu χ ε r L) (sz : L.R ≤ 8 ∧ L.m = 8 - L.R + nb) (d0 : 0 ≤ δ) (l : L.L * δ ≤ ε) (φ : K →+* K) (a : ∀ x, φ (ι x) = ι x) (b : ∀ s ρ, φ (L.dec s ρ) = L.dec s ρ)
    {Rel : Msg → (ℕ → K) → Prop} (hf : ∀ x W, (∀ y, φ (W y) = W y) → ¬ Rel x W → Safe δ (fun o => o.2.1 ≠ ip (nb + 8) o.1 W) (fr x)) :
    (P.VU χ r L fr).Safe ε (fun T o => ∃ f, P.DecU r L T o.2 f ∧ (∀ y, φ (wd (8 - L.R) f y) = wd (8 - L.R) f y) ∧ Rel o.1 (wd (8 - L.R) f)) [] := fun x => by
  refine coin0 e0 fun _ u => ?_
  have fx : ∀ f, Cand P.pK L.n L.k L.a (2 ^ L.R) (fun y => (u y).map L.dec) f → ∀ ρ j, φ (f ρ j) = f ρ j := fun f c ρ j => by
    by_cases z : 2 ^ L.R ≤ ρ ∨ L.k ≤ j; rw [c.1 _ _ z, map_zero]
    refine same v.1 (f := fun j => φ (f ρ j)) (v.2.1.1.trans c.2) (fun x m => ?_) j (by omega)
    obtain ⟨_, e, t⟩ := (mem_filter.1 m).2; obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [t ρ (by omega), ← b, ← t ρ (by omega), ← eval_map_apply, cmb_map, pK, a, cmb_ev]; simp only [mul_comm]
  obtain ⟨J, p1, p2⟩ := list v.1 v.2.2.1 (2 ^ L.R) fun y => (u y).map L.dec
  let Φ := fun I => ∃ f, I ⊆ ag P.pK L.n L.k (2 ^ L.R) (fun y => (u y).map L.dec) f ∧ f ∈ J ∧ Rel x (wd (8 - L.R) f)
  have an : ∀ I I', I ⊆ I' → Φ I' → Φ I := fun _ _ s ⟨f, t, v⟩ => ⟨f, s.trans t, v⟩
  refine (OracleLayers.safe_le ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((card_filter_le _ _).trans p1)) d0).trans l) (OracleLayers.safe_all {f ∈ J | ¬ Rel x (wd (8 - L.R) f)} fun f m =>
    hf x _ (fun _ => fx f ((p2 f).1 (mem_filter.1 m).1) _ _) (mem_filter.1 m).2)).andThen fun o y => (lvwK (Ψ := Φ) v an _ _ _ _ _ fun f m e =>
      ⟨f, Subset.rfl, (p2 f).2 m, by_contra fun n => y f (mem_filter.2 ⟨(p2 f).2 m, n⟩) (e.trans (sz.2 ▸ (ip_wd (Nat.sub_add_cancel sz.1) nb _ f).symm))⟩).andThen fun q z => (IOP.safe_bind ..).2 (IOP.Safe.mono le_rfl ?_ (opu_safe e0 d2 r L (T := []) (Ψ := Φ) ch rfl fun _ => fewK v an z))
  rintro _ k ⟨_, rfl⟩ ⟨g, g1, g2, f, s, m, t⟩
  exact ⟨f, ⟨g, g1, (p2 f).1 m, g2, s⟩, fun _ => fx f ((p2 f).1 m) _ _, t⟩
#print axioms knowU
end Pn
namespace NarrowIop
variable {Q' : Type} [Fintype Q'] (Z : NarrowIop F K Q Q' Msg Cell S) (χ : Cell → Option K) (r : List (Lw K Cell S)) (L : Lw K Cell S)
def col (e : Msg) (rs : List K) (y : K) (s : S) : K := mle rs (fun ρ => Z.d0 e s (ρ + 1)) + y * Z.d0 e s 0
/-- narrow; L = level 0; of Z.P only points, coins and decoders are read -/
noncomputable def VU (Mg : Msg → ℕ → ℕ → ℕ → K) : IOP Msg Cell S ((Msg × Msg) × List K × K × List (List K) × Msg) := .send 8 fun x => .coin 0 fun _ => .commit 0 <| .send Z.nk fun e =>
  (({ Z.N with Mg := Mg x }).front Z.P.dE fun j => ι (Z.P.dF x j)).andThen fun o => ((sr Z.P.dE Z.P.ch Z.k0 o.2.1 o.2.2).bind fun o => (Z.z3 o.2.1).bind fun y => .ret (o, y)).andThen fun z => (Z.P.opu χ r L 0 (Z.col e z.1.1 z.2.1)
    (fun i => z.2.1 * mle z.1.1 (fun ρ => o.1 (Z.ix i ρ)) + if Z.N.zk then push (range z.1.2.2.length) (z.1.2.2.getD · 0) (fun j => some (Z.pos j)) i else 0) z.2.2).bind fun k => .ret ((x, e), z.1.1, z.2.1, k)
def DecU (T : List (Tab S)) (o : (Msg × Msg) × List K × K × List (List K) × Msg) (f : ℕ → ℕ → K) : Prop := let u := T.headD fun _ => none; let v := fun x => (u x).map (Z.d0 o.1.2)
  Z.Cd (2 ^ Z.k0 + 1) v f ∧ ∃ g, let I := Z.P.ptu L u (Z.col o.1.2 o.2.1 o.2.2.1) g; Z.P.Mu T o.2.2.2.2 r L.k 1 o.2.2.2.1 g ∧ L.a ≤ #I ∧ I ⊆ ag Z.pt L.n Z.kd (2 ^ Z.k0 + 1) v f
variable [Fintype Cell] {Z χ r L} {ε : ℝ} (h : Z.OK ε) (n : L.n = Z.n ∧ L.k = Z.kd ∧ L.m = Z.m ∧ L.a = Z.a) (ch : Z.P.Chu χ ε r L)
include h n ch
theorem DecU.one {T o f f'} (a : Z.DecU r L T o f) (b : Z.DecU r L T o f') : f = f' := by
  obtain ⟨c, g, s, p, q⟩ := a; obtain ⟨c', g', s', -, q'⟩ := b; cases Pn.Mu.one r L _ _ _ _ _ ch s s'; cases L; obtain ⟨rfl, rfl, rfl, rfl⟩ := n
  refine funext₂ fun ρ i => ?_
  by_cases z : 2 ^ Z.k0 + 1 ≤ ρ ∨ Z.kd ≤ i; rw [c.1 _ _ z, c'.1 _ _ z]
  refine same h.pt (h.ka.trans p) (fun x m => ?_) i (by omega)
  obtain ⟨_, e, a⟩ := (mem_filter.1 (q m)).2; obtain ⟨_, e', a'⟩ := (mem_filter.1 (q' m)).2; cases e.symm.trans e'; rw [a ρ (by omega), a' ρ (by omega)]
/-- knowU, narrow -/
theorem knowU (d2 : Draw ε (2 / Fintype.card K) χ) {δ} (Mg : Msg → ℕ → ℕ → ℕ → K) (hN : ∀ x, ({ Z.N with Mg := Mg x }).OK δ) (l : Z.L * δ ≤ ε) (φ : K →+* K) (a : ∀ x, φ (ι x) = ι x) (b : ∀ e s ρ, φ (Z.d0 e s (ρ + 1)) = Z.d0 e s (ρ + 1)) (c : ∀ y, φ y = y → y = ∑ b ∈ range 64, Z.N.be b * Z.N.cd y b) :
    (Z.VU χ r L Mg).Safe ε (fun T o => ∃ f, Z.DecU r L T o f ∧ (∀ y, φ (Z.wd f y) = Z.wd f y) ∧ ({ Z.N with Mg := Mg o.1.1 }).Rel (fun j => ι (Z.P.dF o.1.1 j)) (Z.wd f)) [] := fun x => by
  cases L; obtain ⟨rfl, rfl, rfl, rfl⟩ := n
  refine coin0 h.P.e0 fun _ u e => ?_
  have fx : ∀ f, Z.Cd (2 ^ Z.k0 + 1) (fun x => (u x).map (Z.d0 e)) f → ∀ y, φ (Z.wd f y) = Z.wd f y := fun f m y => ds h.pt h.ka φ a m (fun _ s t => by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 t; exact b ..) _
  obtain ⟨P, p1, p2⟩ := list h.pt h.j (2 ^ Z.k0 + 1) fun x => (u x).map (Z.d0 e)
  let Φ := fun I => ∃ f, I ⊆ Z.Ag (2 ^ Z.k0 + 1) (fun x => (u x).map (Z.d0 e)) f ∧ f ∈ P ∧ ({ Z.N with Mg := Mg x }).Rel (fun j => ι (Z.P.dF x j)) (Z.wd f)
  have an : ∀ I I', I ⊆ I' → Φ I' → Φ I := fun _ _ s ⟨f, t, v⟩ => ⟨f, s.trans t, v⟩
  refine (OracleLayers.safe_le ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((card_filter_le _ _).trans p1)) (hN x).e0).trans l) (OracleLayers.safe_all {f ∈ P | ¬ ({ Z.N with Mg := Mg x }).Rel (fun j => ι (Z.P.dF x j)) (Z.wd f)} fun f m =>
    Fr.front_safe Z.P.dE _ (hN x) (fun y => c _ (fx f ((p2 f).1 (mem_filter.1 m).1) y)) (Z.pd f) (mem_filter.1 m).2)).andThen fun o y => (safe_andThen _ _).2 ((lv0 (Ψ := Φ) h an _ _ (fun i ρ => o.1 (Z.ix i ρ)) _ _ fun f m v =>
      ⟨f, Subset.rfl, (p2 f).2 m, by_contra fun n => y f (mem_filter.2 ⟨(p2 f).2 m, n⟩) (ip_wd h _ f ▸ v)⟩).bind fun q w => (z3_safe h an (fun z y s t => ?_) w).bind fun y w =>
      (IOP.safe_bind ..).2 (IOP.Safe.mono le_rfl ?_ (Pn.opu_safe h.P.e0 d2 r _ (T := []) (Ψ := Φ) ch rfl fun f f1 z => ?_)))
  · simp only [Option.map_map, Option.map_eq_some_iff] at t; obtain ⟨_, -, rfl⟩ := t; exact h.nz z _ _
  · rintro _ k ⟨_, rfl⟩ ⟨g, g1, g2, f, s, m, r⟩; exact ⟨f, ⟨(p2 f).1 m, g, g1, g2, s⟩, fx f ((p2 f).1 m), r⟩
  have km : Z.kd ≤ 2 ^ Z.m := by rw [pow_add, pow_add, mul_comm, mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.P.sz.1)
  refine (fun sb a => an _ _ sb (w (fun ρ => if ρ = 0 then f else 0) ⟨fun ρ i o => by beta_reduce; split; exacts [f1 i (o.resolve_left (by omega)), rfl], a.trans (card_le_card sb)⟩ z)) fun y m => ?_
  obtain ⟨c, a, b⟩ := (mem_filter.1 m).2
  exact mem_filter.2 ⟨mem_univ _, _, congrArg (fun z => Option.map _ (Option.map _ (Option.map (Z.d0 e) z))) a, fun ρ v => by
    cases Nat.lt_one_iff.1 v; exact ((cmb_ev ..).trans (sum_subset (range_mono km) fun i _ n => mul_eq_zero_of_right _ (f1 i (by simpa using n)))).trans (sub_eq_zero.1 b).symm⟩
#print axioms knowU
#print axioms DecU.one
end NarrowIop
end RecursiveVerifier
