import Hiding.Proofs.ReleaseInduction
import Hiding.Proofs.ZeroBitTapes
import Acceptance.AcceptanceProofs.Goes
import Acceptance.AcceptanceProofs.GoodAnswers
/-! Rules for bounding the probability that the prover aborts, that is, returns no proof. -/
open Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 300
namespace ByteValidator.WithheldRelease
open TapeTheorems _root_.ByteValidator.Core MarkedBlocks
variable {α β S : Type} [Fintype S] [Nonempty S]
/-- The chance that mark 3 comes while all rounds were new. -/
noncomputable def pf : ℕ → Ms α → ℝ
  | 0, _ => 0
  | T + 1, s => if ∃ m ∈ s.t.hd.2, m.u = 3 then 1 else if ∀ m ∈ s.t.hd.2, m.u < 2 → s.g s.t.hd.1 = none then (U Ans).E fun a => pf T (goZ s a) else 0
theorem pf_ask (T p n) (k : Ans → Q α) (g ms) : pf (T + 1) ⟨.ask p n k, g, ms⟩ = if ∃ m ∈ n, m.u = 3 then 1 else if ∀ m ∈ n, m.u < 2 → g p = none then
    (U Ans).E fun a => let y := (g p).getD (mix (n.bind fun m => if cZ p m a then m.put else none) a)
      pf T ⟨k y, fun x => if x = p then some y else g x, ms ++ (n.map (p, ·)).toList⟩ else 0 := rfl
theorem pf01 : ∀ T (s : Ms α), 0 ≤ pf T s ∧ pf T s ≤ 1
  | 0, _ => ⟨le_rfl, zero_le_one⟩
  | T + 1, s => by
    rw [pf]; split_ifs
    exacts [⟨zero_le_one, le_rfl⟩, ⟨Law.E_nonneg _ fun _ => (pf01 T _).1, Law.E_le _ fun _ => (pf01 T _).2⟩, ⟨le_rfl, zero_le_one⟩]
theorem pf_ge : ∀ T (s : Ms α), (∀ z ∈ s.ms, z.2.u ≠ 3) → (U (Tape T)).P (fun ω => NewZ (.ofFn ω) s ∧ ∃ z ∈ ((List.ofFn ω).foldl goZ s).ms, z.2.u = 3) ≤ pf T s
  | 0, s, h => Law.E_le _ fun ω => (ind_neg fun ⟨_, z, m, e⟩ => h z (by simpa using m) e).le
  | T + 1, s, h => by
    have c : ∀ a (ω : Tape T), List.ofFn (Fin.consEquiv (fun _ => Ans) (a, ω)) = a :: .ofFn ω := fun a ω => by simp [List.ofFn_succ, Fin.consEquiv]
    rw [pf]
    split_ifs with x y
    · exact Law.P_le_one _ _
    all_goals rw [Law.P, ← E_equiv (Fin.consEquiv fun _ => Ans), E_pair]; simp only [c]
    · refine Law.E_mono _ fun a => (Law.P_mono _ fun ω => .imp_left (·.2)).trans (pf_ge T _ fun z m e => (List.mem_append.1 m).elim (h z · e) fun m => x ?_)
      obtain ⟨n, u, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 m)
      exact ⟨n, u, e⟩
    · exact Law.E_le _ fun a => Law.E_le _ fun ω => (ind_neg fun z => y z.1.1).le
theorem pf_bind {f : S → β → Q α} {δ} (d : 0 ≤ δ) (h : ∀ y T g ms, (U S).E (fun σ => pf T ⟨f σ y, g, ms⟩) ≤ δ) :
    ∀ (t : Q β) T g ms, (U S).E (fun σ => pf T ⟨t.bind (f σ), g, ms⟩) ≤ pf T ⟨t, g, ms⟩ + δ
  | .done _, _, _, _ => (h ..).trans (le_add_of_nonneg_left (pf01 _ _).1)
  | .ask .., 0, _, _ => Law.E_le _ fun _ => add_nonneg le_rfl d
  | .ask p n k, T + 1, g, ms => by
    simp only [Q.bind, pf_ask]
    split_ifs
    · exact Law.E_le _ fun _ => le_add_of_nonneg_right d
    · rw [Law.E_comm, ← Law.E_const (U Ans) δ, ← Law.E_add]
      exact Law.E_mono _ fun a => pf_bind d h (k _) T _ _
    · exact Law.E_le _ fun _ => add_nonneg le_rfl d
def Bg (t : Q α) (g : Log) (c : ℝ) : Prop := ∀ T ms, pf T ⟨t, g, ms⟩ ≤ c
variable {c : ℝ} {g : Log} (c0 : 0 ≤ c)
theorem step_le (g : Log) (p a) : g.Le fun x => if x = p then some ((g p).getD a) else g x := fun x b e => by
  dsimp only
  split
  · rename_i u; rw [← u, e]; rfl
  · exact e
theorem Bg.done (a : α) : ∀ T g ms, pf T ⟨.done a, g, ms⟩ ≤ 0
  | 0, _, _ => le_rfl
  | T + 1, _, _ => by rw [pf, if_neg nofun, if_pos nofun]; exact Law.E_le _ fun _ => done a T _ _
theorem ran_mono {h : Log} (l : g.Le h) {y : α} : ∀ {t : Q α}, t.Ran g y → t.Ran h y
  | .done _, x => x
  | .ask .., ⟨a, u, v, w⟩ => ⟨a, l _ _ u, v, ran_mono l w⟩
theorem pf_ran {f f' : β → Q α} : ∀ (t : Q β) T g ms, All (·.u < 2) t → (∀ y h, g.Le h → t.Ran h y → ∀ T ms, pf T ⟨f y, h, ms⟩ ≤ pf T ⟨f' y, h, ms⟩) →
    pf T ⟨t.bind f, g, ms⟩ ≤ pf T ⟨t.bind f', g, ms⟩
  | .done y, _, g, _, _, h => h y g (.refl g) rfl ..
  | .ask .., 0, _, _, _, _ => le_rfl
  | .ask p n k, T + 1, g, ms, al, h => by
    simp only [Q.bind, pf_ask]
    split_ifs with x y
    · rfl
    · refine Law.E_mono _ fun a => pf_ran (k _) T _ _ (al.2 _) fun z h' l r => h z h' ((step_le g p _).trans l) ⟨_, l _ _ (if_pos rfl), fun m e u => ?_, r⟩
      obtain rfl : n = some m := e
      simp only [y m rfl (al.1 m rfl), Option.getD_none, Option.bind_some] at u ⊢
      rw [if_pos ((cZ_mix ..).1 u), mix_mix]
    · rfl
include c0
theorem Bg.ask {p n} {k : Ans → Q α} (u : ∀ m ∈ n, m.u ≠ 3) (h : ∀ a h, g.Le h → h p = some a → Bg (k a) h c) : Bg (.ask p n k) g c
  | 0, _ => c0
  | T + 1, _ => by
    rw [pf, if_neg fun ⟨m, a, b⟩ => u m a b]
    split
    exacts [Law.E_le _ fun a => h _ _ (step_le g p _) (if_pos rfl) .., c0]
theorem Bg.new {p m} {k : Ans → Q α} (u : m.u < 2) (e : Ans → ℝ) (v : (U Ans).E e ≤ c) (h : ∀ a o h, Bg (k (mix o a)) h (e a)) : Bg (.ask p (some m) k) g c
  | 0, _ => c0
  | T + 1, _ => by
    rw [pf, if_neg fun ⟨m, a, b⟩ => by cases a; omega]
    split_ifs with y
    · refine (Law.E_mono _ fun a => ?_).trans v
      simp only [go, Ms.step, Q.hd, show g p = none from y m rfl u]
      exact h ..
    · exact c0
theorem Bg.chain {a m} {e : Ans → Q α} : ∀ k i f r s p d o (g : Log), (∀ h z, g.Le h → gbGo h a k i f r s p d o = some z → Bg (.ask z.1 m e) h c) → Bg (chainQ a m e k i f r s p d) g c
  | 0, _, _, _, _, _, _, _, g, t => t g _ (.refl g) rfl
  | k + 1, _, _, _, _, _, _, o, _, t => .ask c0 nofun fun y h x v => chain k _ _ _ _ _ _ (_ :: o) h fun h' z x' w => t h' z (x.trans x') (by rw [gbGo, x' _ _ v]; exact w)
theorem Bg.pg {e : β → Q α} : ∀ (t : Pg 0 β) (g : Log), (∀ o h, g.Le h → (t.play (·.u.elim0) .done).run h = some o → Bg (e o) h c) → Bg (t.play (·.u.elim0) e) g c
  | .out o, g, h => h o g (.refl g) rfl
  | .ask _ k, _, h => .ask c0 nofun fun a _ l u => pg (k a) _ fun o h' l' v => h o h' (l.trans l') (by rw [Pg.play, Q.run, l' _ _ u]; exact v)
  | .press q _, _, _ => q.u.elim0
omit c0
theorem Bg.all {y : α} {b} : ∀ (l : List (Pg 0 Bool)) (g : Log), (∀ t ∈ l, ∀ h, g.Le h → false ∉ (t.play (·.u.elim0) .done).run h) → Bg (allQ l (.done y) b) g 0
  | [], g, _ => fun T ms => done y T g ms
  | t :: l, g, x => .pg le_rfl t g fun
    | true, h, u, _ => all l h fun t m k v => x t (.tail _ m) k (u.trans v)
    | false, h, u, v => (x t (.head _) h u v).elim
theorem zero_law {b} (l : b ≤ 20) : (U Ans).P (fun a => val (a 0).1 % 2 ^ b ≠ 0) ≤ 1 - 1 / 2 ^ 20 := by
  refine (Law.P_mono _ fun a h (z : zbits 6 a) => h ?_).trans (((U Ans).P_not _).trans_le (sub_le_sub_left (SealProver.zb_ge 6) _))
  have := (a 0).2
  unfold zbits at z
  generalize (a 0).1 = s at *
  rcases s with _ | ⟨x, _ | ⟨y, _ | ⟨w, s⟩⟩⟩ <;> simp at this z
  have e := (by decide +kernel : ∀ w : Byte, w.1 &&& 240 = w → w.1 % 16 = 0) w z.2
  refine Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 l).trans (Nat.dvd_of_mod_eq_zero ?_))
  simp only [val, z.1, Fin.val_zero]; omega
include c0
theorem Bg.tries {b ask co Y} {e : _ → Q α} (l : b ≤ 20) (h : ∀ no k t g c (v : Ans → ℝ), 0 ≤ c → (U Ans).E v ≤ c → (∀ a o h, Bg (t (mix o a)) h (v a)) → Bg (ask no k t) g c)
    (x : ∀ a, co 0 a = some Y ∨ co 0 a = none ∧ ∀ a, co 1 a = some Y) (u : ∀ no s g, Bg (e (some (no, s, Y))) g c) :
    ∀ f no (k : Fin 2) g, (k = 1 → ∀ a, co 1 a = some Y) → Bg (ByteValidator.tries b ask co e f no k) g ((2 - k) * (1 - 1 / 2 ^ 21) ^ f + c)
  | 0, _, k, _, _ => fun _ _ => (pf01 ..).2.trans (by fin_cases k <;> simp <;> linarith)
  | f + 1, no, k, g, w => by
    have r : (0 : ℝ) ≤ (1 - 1 / 2 ^ 21) ^ f := by positivity
    have k1 : (0 : ℝ) ≤ k ∧ (k : ℝ) ≤ 1 := by fin_cases k <;> simp
    refine h _ _ _ _ _ (fun a => ind (val (a 0).1 % 2 ^ b ≠ 0) * (1 - 1 / 2 ^ 21) ^ f + ((1 - k) * (1 - 1 / 2 ^ 21) ^ f + c))
      (add_nonneg (mul_nonneg (by linarith) (by positivity)) c0) ?_ fun a o g => ?_
    · rw [Law.E_add, Law.E_const, Law.E_mul', pow_succ' _ f]
      have := mul_le_mul_of_nonneg_right (zero_law l) r
      generalize (1 - 1 / 2 ^ 21 : ℝ) ^ f = q at *
      have := mul_nonneg k1.1 r
      unfold Law.P at *
      nlinarith
    rw [show mix o a 0 = a 0 from rfl]
    by_cases z : val (a 0).1 % 2 ^ b ≠ 0
    · rw [if_pos z]; exact fun T ms => (tries l h x u f _ k g w T ms).trans_eq (by rw [ind_pos z]; ring)
    rw [if_neg z, ind_neg z, zero_mul, zero_add]
    have y := fun no s T ms => (u no s g T ms).trans (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.2 k1.2) r))
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · rcases x (mix o a) with v | ⟨v, v'⟩ <;> rw [v]
      exacts [y _ _, fun T ms => (tries l h x u f _ 1 g (fun _ => v') T ms).trans_eq (by norm_num)]
    · rw [w rfl]; exact y _ _
omit c0
theorem Bg.rounds {d put} {e : _ → Q α} {y : Fin 7 → Fin 2 → Str} {p : List Str → Bool} (h : ∀ ds ns cs g, Bg (e (d.fin ds ns cs)) g 0) : ∀ (L : List (Fin 7)) w l ds ns cs g,
    (∀ n < L.length, p ((L.take (n + 1)).foldl (fun l i => l ++ [y i (if p (l ++ [y i 0]) then 0 else 1)]) cs)) →
    Bg (ByteValidator.rounds d (fun _ _ _ => 1) put (fun i cs k _ => (some (y i k)).filter fun v => p (cs ++ [v])) e L w l ds ns cs) g (L.length * (2 / 2 ^ 256))
  | [], _, _, _, _, _, _, _ => fun T ms => (h _ _ _ _ T ms).trans (by simp)
  | i :: L, w, l, ds, ns, cs, g, x => fun T ms => by
    have x0 : p (cs ++ [y i (if p (cs ++ [y i 0]) then 0 else 1)]) := x 0 (Nat.succ_pos _)
    refine (Bg.tries (c := L.length * (2 / 2 ^ 256)) (Y := y i (if p (cs ++ [y i 0]) then 0 else 1)) (by positivity) (by unfold bts; split <;> omega)
      (fun _ _ _ g _ v c0 a b => Bg.chain c0 _ _ _ _ _ _ _ [] g fun _ _ _ _ => .new c0 one_lt_two v a b) (fun _ => ?_)
      (fun _ _ g => rounds h L _ _ _ _ _ g fun n u => x (n + 1) (Nat.succ_lt_succ u)) _ 0 0 g nofun T ms).trans ?_
    · by_cases q : p (cs ++ [y i 0]) <;> simp [q, Option.filter] at x0 ⊢
      exact x0
    · have := (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 2 ^ 21 * 256 ≤ 2 ^ (bts i + 11) by unfold bts; split <;> norm_num)).trans (Reach.few' 21 256)
      generalize (1 - 1 / 2 ^ 21 : ℝ) ^ _ = q at *
      simp only [List.length_cons, Fin.val_zero]; push_cast; linarith
end ByteValidator.WithheldRelease
