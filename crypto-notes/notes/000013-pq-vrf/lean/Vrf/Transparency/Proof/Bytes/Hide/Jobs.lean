import Vrf.Transparency.Proof.Bytes.Hide.Honest
import Vrf.Vole.Proof.Hide.Until
/-! # The two games agree until the bad event -/
noncomputable section
namespace Vrf.Transparency.Bytes
open Classical Common Vrf.Vole Vrf.Vole.Gadget Vrf.Vole.Sound Function Nizk
open scoped ENNReal
variable {cap cn : ℕ} {h : ∀ long, Builds long} {D t n : ℕ}

abbrev St := Bool × Claim
abbrev Wit := Σ long, Keys2 long
abbrev Made (h : ∀ long, Builds long) (cap D cn : ℕ) (s : St) := (jobOf (cap := cap) h D s).O.Made ((jobOf h D s).F.faker cn)
abbrev Sim (h : ∀ long, Builds long) (cap D cn : ℕ) := List (Σ s, Option (Made h cap D cn s))
abbrev Lg (cap : ℕ) := Log (Ans cap)
def str (h : ∀ long, Builds long) (cap D : ℕ) (s : St) (w : Wit) : Bits (jobOf (cap := cap) h D s).T := (pick s.1 w).elim 0 (jobOf h D s).fill
def Served (h : ∀ long, Builds long) (cap D : ℕ) (s : St) : Prop := (jobOf (cap := cap) h D s).ok ∧ Live s
/-- A simulated proof: its salt, its last digest, its place, and its hidden labels. -/
structure Done where (σ dig k : ℕ) (mark : G.E → Pt)
def done (s : St) (w : Wit) (m : Made h cap D cn s) (k : ℕ) : Done := ⟨m.σ.val, m.h.1, k, fun e =>
  (jobOf h D s).labelPt m.σ e (m.note e + (jobOf (cap := cap) h D s).S.cut (Sum.elim 0 (str h cap D s w)))⟩
def firsts (h : ∀ long, Builds long) (cap D : ℕ) (L : List (St × Wit)) := L.filter fun x => Served h cap D x.1
def jobs : List (St × Wit) → Sim h cap D cn → List Done
  | x :: L, y :: l => (y.2.map fun m => done y.1 x.2 m l.length).toList ++ jobs L l
  | _, _ => []
abbrev Cn (cap : ℕ) := Twig cap × (Fin 11 → Fin (2 ^ cap)) × (G.E → Fin (2 ^ cap))
abbrev Ω (cap n : ℕ) := Fin n → Cn cap
def Ω.at (ω : Ω cap n) (k : ℕ) : Cn cap := if h : k < n then ω ⟨k, h⟩ else Classical.arbitrary _
def Done.hid (j : Done) (u : Seeds) (z : Pt) : Prop := Item.treeAt j.σ u z ∨ ∃ e, z = j.mark e
def Done.ground (j : Done) (z : Pt) : Prop := ∃ i, z = .last j.dig i ∧ i < 2 ^ 32
def bad (L : List (St × Wit)) (l : Sim h cap D cn) (log : Lg cap) (ω : Ω cap n) : Prop :=
  (∃ y ∈ l, y.2 = none) ∨ (∃ j ∈ jobs (firsts h cap D L) l, ∃ z ∈ log, j.ground z.1 ∨ j.hid (ω.at j.k).1.1 z.1) ∨
    ¬ (jobs (firsts h cap D L) l).Pairwise fun j j' => j.dig ≠ j'.dig ∧ ∀ z, ¬ (j.hid (ω.at j.k).1.1 z ∧ j'.hid (ω.at j'.k).1.1 z)
variable {L L' : List (St × Wit)} {l : Sim h cap D cn}
theorem mem_jobs : ∀ {L : List (St × Wit)} {l : Sim h cap D cn} {j}, L.map Prod.fst = l.map Sigma.fst → j ∈ jobs L l →
    ∃ s w m k, j = done s w m k ∧ k < l.length ∧ (s, w) ∈ L ∧ ⟨s, some m⟩ ∈ l
  | [], _, _, _, m => by simp [jobs] at m
  | _ :: _, [], _, _, m => by simp [jobs] at m
  | (s, w) :: L, ⟨s', y⟩ :: l, j, e, m => by
    obtain ⟨rfl, e'⟩ := List.cons.inj e
    rcases List.mem_append.1 m with m | m
    · rcases y with _ | y
      · cases m
      · exact ⟨_, w, y, _, List.mem_singleton.1 m, Nat.lt_succ_self _, .head _, .head _⟩
    · obtain ⟨s, w, m, k, a, b, c, d⟩ := mem_jobs e' m
      exact ⟨s, w, m, k, a, b.trans (Nat.lt_succ_self _), .tail _ c, .tail _ d⟩
theorem jobs_mem : ∀ {L : List (St × Wit)} {l : Sim h cap D cn}, L.map Prod.fst = l.map Sigma.fst → ∀ {s m}, ⟨s, some m⟩ ∈ l →
    ∃ j ∈ jobs L l, j.dig = m.h.1
  | [], [], _, _, _, m => by cases m
  | [], _ :: _, e, _, _, _ => by cases e
  | _ :: _, [], e, _, _, _ => by cases e
  | x :: L, z :: l, e, s, m, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨done s x.2 m l.length, List.mem_append_left _ (.head _), rfl⟩
    · obtain ⟨j, hj, a⟩ := jobs_mem (List.cons.inj e).2 hm
      exact ⟨j, List.mem_append_right _ hj, a⟩
theorem set_ne {z} (e : (system h D t cn).set l z ≠ none) : ∃ s m, ⟨s, some m⟩ ∈ l ∧ ∃ i, z = .last m.h.1 i ∧ i < 2 ^ 32 := by
  obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 e
  obtain ⟨⟨s, y⟩, hy, e⟩ := List.exists_of_findSome?_eq_some e
  obtain ⟨m, rfl, e⟩ : ∃ m, y = some m ∧ ((jobOf h D s).F.faker cn).install m.plan m.h z = some v := Option.bind_eq_some_iff.1 e
  exact ⟨s, m, hy, install_ne (x := (jobOf h D s).toItem) (e ▸ Option.some_ne_none _)⟩
theorem set_cons (s) (m : Option (Made h cap D cn s)) (z) : (system h D t cn).set (⟨s, m⟩ :: l) z =
    (m.bind fun m => ((jobOf h D s).F.faker cn).install m.plan m.h z).or ((system h D t cn).set l z) := by
  show List.findSome? _ _ = Option.or _ (List.findSome? _ _)
  rw [List.findSome?_cons]; split <;> simp [*]
theorem set_full {s m i} (hm : ⟨s, some m⟩ ∈ l) (hi : i < 2 ^ 32) : (system h D t cn).set l (.last m.h.1 i) ≠ none := fun e =>
  nomatch (List.findSome?_eq_none_iff.1 e _ hm).symm.trans (Item.install_at (cn := cn) (jobOf h D s).toItem m.plan m.h hi)
theorem ground_sort {j : Done} {z} (g : j.ground z) : z.sort = 3 := by obtain ⟨_, rfl, -⟩ := g; rfl
theorem hid_sort (al : L.map Prod.fst = l.map Sigma.fst) {j u z} (m : j ∈ jobs L l) (a : j.hid u z) : z.sort ≠ 3 := by
  obtain ⟨s, w, m, k, rfl, -⟩ := mem_jobs al m
  rcases a with ⟨_, -, rfl | rfl⟩ | ⟨_, rfl⟩ <;> nofun
theorem at_update (ω : Ω cap n) {k} (hk : k < n) (γ) : Ω.at (update ω ⟨k, hk⟩ γ) k = γ := by simp [Ω.at, hk]
theorem at_update_ne (ω : Ω cap n) {k} (hk : k < n) (γ) {i} (e : i ≠ k) : Ω.at (update ω ⟨k, hk⟩ γ) i = ω.at i := by
  unfold Ω.at; split
  · exact update_of_ne (fun c => e (congrArg Fin.val c)) ..
  · rfl
theorem bad_grows {log log' : Lg cap} {ω : Ω cap n} (e : log ⊆ log') (b : bad L l log ω) : bad L l log' ω :=
  b.imp_right (Or.imp_left fun ⟨j, hj, z, hz, a⟩ => ⟨j, hj, z, e hz, a⟩)
theorem bad_cons {log log' : Lg cap} {ω ω' : Ω cap n} {x y} (al : (firsts h cap D L).map Prod.fst = l.map Sigma.fst)
    (f : firsts h cap D L' = x :: firsts h cap D L) (e : log ⊆ log') (a : ∀ k < l.length, ω'.at k = ω.at k) (b : bad L l log ω) :
    bad L' (y :: l) log' ω' := by
  have lt {j} (m : j ∈ jobs (firsts h cap D L) l) : j.k < l.length := by obtain ⟨_, _, _, _, rfl, c, -⟩ := mem_jobs al m; exact c
  unfold bad; rw [f]
  refine b.imp (fun ⟨z, hz, b⟩ => ⟨z, List.mem_cons_of_mem _ hz, b⟩) (Or.imp (fun ⟨j, hj, z, hz, b⟩ =>
    ⟨j, List.mem_append_right _ hj, z, e hz, by rwa [a _ (lt hj)]⟩) fun b p => b ?_)
  exact ((List.pairwise_append.1 p).2.1).imp_of_mem fun {j j'} hj hj' b => by rwa [a _ (lt hj), a _ (lt hj')] at b

structure Inv (t n k : ℕ) (L : List (St × Wit)) (l : Sim h cap D cn) (log : Lg cap) (T : Tb cap) (O : Ω cap n → Tb cap) : Prop where
  cover : ∀ z, T z ≠ none → Logged log z
  room : l.length + k ≤ n
  align : (firsts h cap D L).map Prod.fst = l.map Sigma.fst
  ground : ∀ ω z, z.sort = 3 → O ω z = (system h D t cn).set l z
  hid : ∀ ω z, z.sort ≠ 3 → O ω z ≠ none → ∃ j ∈ jobs (firsts h cap D L) l, j.hid (ω.at j.k).1.1 z
  near : ∀ ω ω', (∀ k < l.length, ω'.at k = ω.at k) → O ω' = O ω
variable {k : ℕ} {log : Lg cap} {T : Tb cap} {O : Ω cap n → Tb cap} {ω : Ω cap n} {s : St} {w : Wit}
theorem Inv.owner (I : Inv t n k L l log T O) {z} (e : O ω z ≠ none) : ∃ j ∈ jobs (firsts h cap D L) l, j.ground z ∨ j.hid (ω.at j.k).1.1 z := by
  by_cases g : z.sort = 3
  · rw [I.ground ω z g] at e
    obtain ⟨s, m, hm, e⟩ := set_ne e
    obtain ⟨j, hj, a⟩ := jobs_mem I.align hm
    exact ⟨j, hj, .inl (by rw [Done.ground, a]; exact e)⟩
  · obtain ⟨j, hj, e⟩ := I.hid ω z g e
    exact ⟨j, hj, .inr e⟩
theorem Inv.free (I : Inv t n k L l log T O) {log' : Lg cap} (b : ¬ bad L l log' ω) {z} (hz : Logged log' z) : O ω z = none := by_contra fun c => by
  obtain ⟨j, hj, e⟩ := I.owner c
  obtain ⟨y, hy, rfl⟩ := hz
  exact b (.inr (.inl ⟨j, hj, y, hy, e⟩))
theorem Inv.apart (I : Inv t n k L l log T O) {m log'} {ω' : Ω cap n} (f : firsts h cap D L' = (s, w) :: firsts h cap D L)
    (a : ∀ k < l.length, ω'.at k = ω.at k) (b : ¬ bad L' (⟨s, some m⟩ :: l) log' ω') : (∀ z, Logged log' z → O ω z = none) ∧
      ∀ z, (done s w m l.length).hid (ω'.at l.length).1.1 z ∨ (done s w m l.length).ground z → ¬ Logged log' z ∧ O ω z = none := by
  have mine : done s w m l.length ∈ jobs (firsts h cap D L') (⟨s, some m⟩ :: l) := by rw [f]; exact .head _
  refine ⟨fun z => I.free fun c => b (bad_cons I.align f (List.Subset.refl _) a c), fun z hz => ⟨?_, by_contra fun c => ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩
    exact b (.inr (.inl ⟨_, mine, y, hy, hz.symm⟩))
  · obtain ⟨j, hj, e⟩ := I.owner c
    refine b (.inr (.inr fun p => ?_))
    rw [f] at p
    obtain ⟨p, q⟩ := (List.pairwise_cons.1 p).1 j hj
    have lt : j.k < l.length := by obtain ⟨_, _, _, _, rfl, c, -⟩ := mem_jobs I.align hj; exact c
    rcases hz with hz | hz <;> rcases e with e | e
    · exact hid_sort (by rw [f]; exact congrArg (s :: ·) I.align) mine hz (ground_sort e)
    · exact q z ⟨hz, by rwa [a _ lt]⟩
    · obtain ⟨_, rfl, -⟩ := hz; obtain ⟨_, e, -⟩ := e; exact p (Pt.last.inj e).1
    · exact hid_sort I.align hj e (ground_sort hz)

theorem Item.step {x : Item cap} (pl : x.Plain) (hc : x.F.tape + 256 ≤ cap) (hn : cn ≤ 2 ^ 32) (hm : masks x.z ≤ 1476) (gr : x.L.rel.Graded 9)
    {w : Bits x.T} (tr : x.L.True x.s (Lists.inK K (Sum.elim 0 w))) (φ : Option Bytes → Run cap Prop) {H : Tb cap}
    (cover : ∀ z, T z ≠ none → Logged log z) (Bad : Option (Whole x.O (x.F.faker cn)) × Lg cap → Cn cap → Prop) (h0 : ∀ γ, Bad (none, log) γ)
    (hB : ∀ f L' γ, ¬ Bad (some f, L') γ → (∀ z, Logged L' z → H z = none) ∧ ∀ z, (Item.veil pl hc hn).hid (Sum.elim 0 w) f.1 γ.1 z ∨
      (Item.veil pl hc hn).spot f.1.h z → ¬ Logged L' z ∧ H z = none) :
    sc (law cap) ((sample (unif (Fin 2048 → Word 128)) >>= fun c => x.F.proveTo cn (read c) x.s w) >>= φ) (atop T H) ≤
    mean (lawWith (ro (law cap)) (record (x.whole cn w) log) T) fun r => mean (unif (Cn cap)) fun γ => if Bad r.1 γ then 1 else
      sc (law cap) (φ (r.1.1.map fun f => x.bytes f.1.π)) (atop r.2 (atop H (r.1.1.elim (fun _ => none)
        ((Item.veil pl hc hn).entries (x.L.say x.s (Sum.elim 0 w)) (Sum.elim 0 w) · γ)))) := by
  have step {α β : Type} (μ : PMF α) (f : α → Run cap β) (ψ) : mean (lawWith (ro (law cap)) (record (sample μ >>= f) log) T) ψ =
      mean μ fun x => mean (lawWith (ro (law cap)) (record (f x) log) T) ψ := mean_bind ..
  rw [Item.sc_prove pl hc hn hm, Item.whole, step]
  refine mean_mono _ fun σ _ => ?_
  refine (Veil.one_step' (Y := Item.veil pl hc hn) (sent := σ) (σ := σ) exact_G gr (x.L.complete _ _ tr) (fun π => φ (π.map x.bytes)) _ _
    T cover Bad h0 hB).trans (mean_mono _ fun b _ => mean_mono _ fun γ _ => le_of_eq ?_)
  rw [Option.map_map]; rfl
theorem Kind.graded {x : Item cap} {a l} (k : Kind h D x a l) (ex : KeysExact) : x.L.rel.Graded 9 := by
  cases k <;> exact (task_fit ex _ _).1
theorem firsts_cons (g : Served h cap D s) : firsts h cap D ((s, w) :: L) = (s, w) :: firsts h cap D L := List.filter_cons_of_pos (decide_eq_true g)
theorem firsts_skip (g : ¬ Served h cap D s) : firsts h cap D ((s, w) :: L) = firsts h cap D L := List.filter_cons_of_neg (by simpa using g)
abbrev All (h : ∀ long, Builds long) (cap D cn : ℕ) (s : St) := Whole (jobOf (cap := cap) h D s).O ((jobOf h D s).F.faker cn)
def out (s : St) (l : Sim h cap D cn) (b : Option (All h cap D cn s)) : Option Bytes × Sim h cap D cn :=
  (b.map fun f => (jobOf h D s).bytes f.1.π, ⟨s, b.map (·.1)⟩ :: l)
theorem sim_same (g : Served h cap D s) (w) (l : Sim h cap D cn) :
    ((system h D t cn).simulate s l).Same (out s l <$> (jobOf h D s).whole cn (str h cap D s w)) := by
  refine .trans (.of_eq (if_pos g)) (.trans ((Item.fake_whole (str h cap D s w)).left _) (.of_eq ?_))
  exact (bind_map_left ..).trans (.trans (bind_congr fun b => by cases b <;> rfl) (map_eq_pure_bind ..).symm)
theorem sim_skip (g : ¬ Served h cap D s) (l : Sim h cap D cn) : (system h D t cn).simulate s l = pure (none, l) := if_neg g
theorem record_same (g : Served h cap D s) (w) (l : Sim h cap D cn) (log) : (record ((system h D t cn).simulate s l) log).Same
    ((fun b => (out s l b.1, b.2)) <$> record ((jobOf h D s).whole cn (str h cap D s w)) log) :=
  ((sim_same g w l).serve _ log).trans (.of_eq (serve_map ..))
variable (hc : 2 ^ 15 + 320 * D ≤ cap) (hn : cn ≤ 2 ^ 32)
def veilOf (g : Served h cap D s) := Item.veil (cn := cn) (kind s g.1).plain ((kind s g.1).cost.2.1.trans hc) hn
def neatOf (g : Served h cap D s) : (veilOf hc hn g).Neat := Item.neat ..
theorem mem_whole {w r} (hr : r ∈ (lawWith (ro (law cap)) (record ((jobOf h D s).whole cn w) log) T).support) : ∃ σ,
    r ∈ (lawWith (ro (law cap)) (record (Veil.tail ((jobOf h D s).F.faker cn) (jobOf h D s).s ((jobOf h D s).L.say (jobOf h D s).s (Sum.elim 0 w)) σ σ) log) T).support :=
  let ⟨σ, _, a⟩ := (PMF.mem_support_bind_iff ..).1 hr; ⟨σ, a⟩
def adds (g : Served h cap D s) (w : Wit) (O : Ω cap n → Tb cap) (k : ℕ) (b : Option (All h cap D cn s)) (ω : Ω cap n) : Tb cap :=
  atop (O ω) (b.elim (fun _ => none) ((veilOf hc hn g).entries ((jobOf h D s).L.say (jobOf h D s).s (Sum.elim 0 (str h cap D s w))) (Sum.elim 0 (str h cap D s w)) · (ω.at k)))
theorem inv_new (g : Served h cap D s) (I : Inv t n (k + 1) L l log T O) (r)
    (hr : r ∈ (lawWith (ro (law cap)) (record ((jobOf h D s).whole cn (str h cap D s w)) log) T).support) :
    Inv t n k ((s, w) :: L) (out s l r.1.1).2 r.1.2 r.2 (adds hc hn g w O l.length r.1.1) := by
  obtain ⟨σ, hσ⟩ := mem_whole hr
  refine ⟨record_covers _ _ I.cover r hr, by have := I.room; simp only [out, List.length_cons]; omega,
    by rw [firsts_cons g]; exact congrArg (s :: ·) I.align, fun ω z hz => ?_, fun ω z hz e => ?_, fun ω ω' a => ?_⟩
  · refine .trans ?_ (set_cons ..).symm
    rw [← I.ground ω z hz, adds]
    rcases r.1.1 with _ | b
    · rfl
    · refine congrArg (Option.or · _) ?_
      exact (congrArg (Option.or _) (atop_eq_none.2 ⟨by_contra fun c => by have := Veil.early_sort c; omega,
        by_contra fun c => by have := Veil.marks_sort c; omega⟩)).trans Option.or_none
  · rw [firsts_cons g]
    rcases atop_ne e with e | e
    · obtain ⟨j, hj, e⟩ := I.hid ω z hz e
      exact ⟨j, List.mem_append_right _ hj, e⟩
    rcases Veil.after (neatOf hc hn g) hσ with c | ⟨f, c, -, nt, -⟩
    · rw [c] at e; exact (e rfl).elim
    rw [c] at e ⊢
    exact ⟨done s w f.1 l.length, .head _, Item.hid_kind _ _ _ ((Veil.entries_ne nt e).resolve_right fun c => hz ((veilOf hc hn g).spot_sort _ _ c))⟩
  · rw [adds, adds, I.near ω ω' fun k hk => a k (hk.trans (Nat.lt_succ_self _)), a _ (Nat.lt_succ_self _)]
theorem prove_str (g : Served h cap D s) (r : rel s w) : (system h D t cn).prove s w = sample (unif (Fin 2048 → Word 128)) >>= fun c =>
    (jobOf h D s).F.proveTo cn (read c) (jobOf (cap := cap) h D s).s (str h cap D s w) := by
  obtain ⟨κ, e, -⟩ := r
  refine (if_pos g).trans ?_
  rw [str, show pick s.1 w = some κ from e]; rfl
theorem str_honest (ex : KeysExact) (g : Served h cap D s) (r : rel s w) : let A := jobOf (cap := cap) h D s
    A.L.True A.s (Lists.inK K (Sum.elim 0 (str h cap D s w))) ∧ ⟨_, A.read (str h cap D s w)⟩ = w ∧ str h cap D s w ≠ 0 ∧ 128 ≤ A.F.ℓ := by
  obtain ⟨κ, e, r⟩ := r
  have := honest (cap := cap) (h := h) (D := D) ex s g.1 g.2 r
  rw [str, show pick s.1 w = some κ from e]
  refine ⟨this.1, ?_, this.2.2⟩
  obtain ⟨long, κ'⟩ := w
  unfold pick at e
  split at e <;> cases e
  next c => cases c; exact congrArg _ this.2.1
theorem le_new (ex : KeysExact) (g : Served h cap D s) (r : rel s w) (I : Inv t n (k + 1) L l log T O) (φ : Option Bytes → Run cap Prop) :
    mean (unif (Ω cap n)) (fun ω => if bad L l log ω then 1 else sc (law cap) ((system h D t cn).prove s w >>= φ) (atop T (O ω))) ≤
    mean (lawWith (ro (law cap)) (record ((jobOf h D s).whole cn (str h cap D s w)) log) T) fun r => mean (unif (Ω cap n)) fun ω =>
      if bad ((s, w) :: L) (out s l r.1.1).2 r.1.2 ω then 1 else sc (law cap) (φ (out s l r.1.1).1) (atop r.2 (adds hc hn g w O l.length r.1.1 ω)) := by
  have hk : l.length < n := by have := I.room; omega
  have re (F : Ω cap n → ℝ≥0∞) : mean (unif (Ω cap n)) F = mean (unif (Ω cap n)) fun ω =>
      mean (unif (Cn cap)) fun γ => F (update ω ⟨l.length, hk⟩ γ) := mean_unif_update _ F
  conv_rhs => enter [2, r]; rw [re]
  rw [mean_comm]
  refine mean_mono _ fun ω _ => ?_
  have near (γ) (i) (hi : i < l.length) := at_update_ne ω hk γ hi.ne
  split
  · next b =>
    exact le_mean _ fun r hr => le_mean _ fun γ _ =>
      (if_pos (bad_cons I.align (firsts_cons g) (lawWith_leaves (record_grows _ _) _ r hr) (near γ) b)).ge
  have kd := kind s g.1
  rw [prove_str g r]
  refine (Item.step kd.plain (kd.cost.2.1.trans hc) hn kd.cost.2.2 (kd.graded ex) (str_honest ex g r).1 φ I.cover
    (fun b γ => bad ((s, w) :: L) (out s l b.1).2 b.2 (update ω ⟨_, hk⟩ γ)) (fun γ => .inl ⟨_, .head _, rfl⟩) fun f L' γ c => ?_).trans
    (mean_mono _ fun b _ => mean_mono _ fun γ _ => le_of_eq ?_)
  · have := I.apart (firsts_cons g) (near γ) c
    rw [at_update] at this
    exact ⟨this.1, fun z a => this.2 z (a.imp_left (Item.hid_kind _ _ _))⟩
  · rw [adds, at_update, I.near ω _ (near _)]; rfl
variable (h t) in
def veiling (ex : KeysExact) (n : ℕ) : Until (system (cap := cap) h D t cn) (law cap) (unif (Ω cap n)) where
  Inv := Inv t n
  bad := bad
  grows _ := bad_grows (List.subset_cons_self ..)
  set I e _ := by
    obtain ⟨_, _, -, _, c, -⟩ := set_ne (e ▸ Option.some_ne_none _)
    exact (I.ground _ _ (by rw [c]; rfl)).trans e
  pass I _ b := I.free b ⟨_, List.mem_cons_self, rfl⟩
  keep := fun {_ _ _ log _ _ z} I r hr => { I with
    cover := record_covers (law cap) (call z) I.cover ((r.1, ⟨z, r.1⟩ :: log), r.2)
      ((PMF.mem_support_bind_iff ..).2 ⟨r, hr, by simp [record, Prog.serve, lawWith]⟩) }
  less I := { I with room := by have := I.room; omega }
  step := fun {k L l log T O s w} I a => by
    by_cases g : Served h cap D s
    · exact ⟨_, record ((jobOf h D s).whole cn (str h cap D s w)) log, fun b => (out s l b.1, b.2), fun b => adds hc hn g w O l.length b.1,
        (record_same g w l log).symm, inv_new hc hn g I, le_new hc hn ex g a.1 I⟩
    have b (ω : Ω cap n) : bad ((s, w) :: L) l log ω = bad L l log ω := by unfold bad; rw [firsts_skip g]
    refine ⟨Unit, pure (), fun _ => ((none, l), log), fun _ => O, .of_eq (congrArg (record · log) (sim_skip g l)).symm, fun r hr => ?_, fun φ => ?_⟩
    · obtain rfl := mem_lawWith_pure.1 hr
      exact ⟨I.cover, by have := I.room; dsimp only; omega, (firsts_skip g).symm ▸ I.align, I.ground, (firsts_skip g).symm ▸ I.hid, I.near⟩
    · rw [mean_lawWith_pure]
      refine mean_mono _ fun ω _ => ?_
      rw [b, show (system h D t cn).prove s w = pure none from if_neg g]; rfl
end Vrf.Transparency.Bytes
