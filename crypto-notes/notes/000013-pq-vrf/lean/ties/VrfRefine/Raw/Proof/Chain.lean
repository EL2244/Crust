import Vrf.Math.Asked
import VrfRefine.Raw.Proof.ChainRuns
import Common.OracleGames.Proof.CountLaw
/-! # Chains: heads are drawn after the ideal run, where the bad event is rare -/
noncomputable section
namespace VrfRefine.Raw.Proof
open Classical Common Function Vrf.Core Vrf.Handles Vrf.Early
open scoped ENNReal
variable {S U P D B α : Type} {m n : ℕ} (β : PMF B) (c : Chain S U P D B m)

def grow : S ⊕ U ⊕ P → List U → List U | .inr (.inl u), l => if u ∈ l then l else u :: l | _, l => l
/-- The ideal run, with a list of the seeded points that were called. -/
def listed : Host (Both c) (List U × St c) := fun x s => (late β c x s.2).map fun r => (r.1, grow x s.1, r.2)
/-- The mean over the heads of the listed points. -/
def filled (s : List U × St c) (ψ : St c → ℝ≥0∞) : ℝ≥0∞ := mean (fill β c s.1 s.2.2.1) fun Z => ψ (s.2.1, Z, s.2.2.2)
theorem early_step (x s) (ψ : Both c x → St c → ℝ≥0∞) : filled β c s (fun t => mean (early β c x t) fun r => ψ r.1 r.2) =
    mean (listed β c x s) fun r => filled β c r.2 (ψ r.1) := by
  obtain ⟨l, K, Z, M⟩ := s
  rcases x with s | u | y <;> simp only [filled, early, listed, late_point, mean_map, mean_bind, grow]
  · rcases late_string β c s K with ⟨_, -, e⟩ | ⟨u, -, e⟩ | ⟨_, _, _, -, -, e⟩ | ⟨-, -, -, e⟩ <;> simp only [e, mean_map]
    exacts [mean_comm .., fill_swap β c s l Z fun v Z' => ψ v (update K (c.seed v) ((K (c.seed v)).or (some u)), Z', M),
      mean_comm .., fill_swap β c s l Z fun v Z' => ψ v (K, Z', M)]
  · rw [mean_comm (model β c _ M)]
    split_ifs with h
    · refine mean_congr _ fun Z' h' => ?_
      obtain ⟨v, e⟩ := fill_has β c l Z Z' h' u h
      rw [mean_ro_some _ e]
    · rw [mean_fill_cons]
  · exact mean_comm ..
theorem early_run (ψ : α → St c → ℝ≥0∞) (p : Prog _ (Both c) α) :
    ∀ s, filled β c s (fun t => mean (lawWith (early β c) p t) fun r => ψ r.1 r.2) =
      mean (lawWith (listed β c) p s) fun r => filled β c r.2 (ψ r.1) := by
  induction p with
  | ret a => intro s; simp only [lawWith, mean_pure]
  | draw l k ih => intro s; simp only [lawWith, mean_bind, ← ih]; exact mean_comm ..
  | ask x k ih =>
    intro s; simp only [lawWith, mean_bind, ← ih]
    exact early_step β c x s fun a t => mean (lawWith (early β c) (k a) t) fun r => ψ r.1 r.2

variable {β c} {g : ℝ≥0∞} (R : Roles c) (sp : ∀ d, β.map c.seed d ≤ g) (T : Finset U)
abbrev marks : S ⊕ U ⊕ P → Bool := fun | .inl _ => true | .inr (.inl u) => u ∉ T | .inr (.inr _) => false
/-- At most N seeds are met in all, the points of T are listed, and each seed of the private table is noted. -/
def Fine (c : Chain S U P D B m) (N k : ℕ) (s : List U × St c) : Prop :=
  seeds c s.2.2.1 + s.1.length + k ≤ N ∧ (∀ u ∈ T, u ∈ s.1) ∧ ∀ u d, Has c s.2.2.1 u d → s.2.1 d ≠ none
include R in
theorem fine_step {N : ℕ} (x s k) (hk : (marks T x).toNat ≤ k) (h : Fine T c N k s) :
    ∀ r ∈ (listed β c x s).support, Fine T c N (k - (marks T x).toNat) r.2 := by
  obtain ⟨l, K, Z, M⟩ := s
  obtain ⟨h₁, h₂, h₃⟩ := h
  have same j : seeds c Z + l.length + (k - j : ℕ) ≤ N := le_trans (by gcongr; exact Nat.sub_le ..) h₁
  have more {a : ℕ∞} (hk : 1 ≤ k) : a + 1 + (k - 1 : ℕ) = a + k := by
    rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' hk]
  rcases x with s | u | y <;> simp only [listed, late_point, PMF.mem_support_map_iff, grow]
  · have step {r} (hr : r ∈ (hash β s Z).support) : seeds c r.2 + l.length + (k - 1 : ℕ) ≤ N :=
      le_trans (by gcongr; exact seeds_step R hr) (((congrArg (· + _) (add_right_comm ..)).trans (more hk)).trans_le h₁)
    rcases late_string β c s K with ⟨_, -, e⟩ | ⟨u, rfl, e⟩ | ⟨_, _, _, -, -, e⟩ | ⟨-, nh, -, e⟩ <;>
      simp only [e, PMF.mem_support_map_iff] <;> rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    · exact ⟨same _, h₂, h₃⟩
    · refine ⟨step hr, h₂, fun a d k => ?_⟩
      by_cases e : d = c.seed r.1
      · subst e; simp
      · simp only [update_of_ne e]
        rcases mem_hash β hr with ⟨o, -⟩ | ⟨o, -⟩ <;> simp only [o] at k
        exacts [h₃ a d k, h₃ a d (k.cases.resolve_left fun a => e a.2.symm)]
    · exact ⟨same _, h₂, h₃⟩
    · refine ⟨step hr, h₂, fun a d k => ?_⟩
      rcases mem_hash β hr with ⟨o, -⟩ | ⟨o, -⟩ <;> simp only [o] at k
      exacts [h₃ a d k, h₃ a d (k.cases.resolve_left fun e => nh a e.1)]
  · rintro _ ⟨_, ⟨r, -, rfl⟩, rfl⟩
    split_ifs with i; · exact ⟨same _, h₂, h₃⟩
    have e : (marks (S := S) (P := P) T (.inr (.inl u))).toNat = 1 := by simp [mt (h₂ u) i]
    rw [e] at hk ⊢
    refine ⟨le_trans (le_of_eq ?_) h₁, fun a ha => List.mem_cons_of_mem _ (h₂ a ha), h₃⟩
    simp only [List.length_cons, Nat.cast_succ, ← add_assoc]; exact more hk
  · rintro _ ⟨_, ⟨r, -, rfl⟩, rfl⟩; exact ⟨same _, h₂, h₃⟩
include R sp
theorem bad_step {N : ℕ} (x s k) (h : Fine T c N k s) : mean (listed β c x s) (fun r => filled β c r.2 fun t => ind (Bad c t.2.1)) ≤
    filled β c s (fun t => ind (Bad c t.2.1)) + (marks T x).toNat * (N * g) := by
  obtain ⟨l, K, Z, M⟩ := s
  obtain ⟨h₁, h₂, h₃⟩ := h
  have h₀ : seeds c Z + l.length ≤ N := le_self_add.trans h₁
  rcases x with s | u | y <;> simp only [listed, filled, late_point, mean_map, grow, mean_const]
  · rcases late_string β c s K with ⟨_, -, e⟩ | ⟨u, rfl, e⟩ | ⟨_, _, _, -, -, e⟩ | ⟨-, nh, nl, e⟩ <;>
      simp only [e, mean_map, mean_const, Bool.toNat_true, Nat.cast_one, one_mul]
    · exact le_self_add
    · rw [← fill_swap β c _ l Z fun _ Z' => ind (Bad c Z'), ← mean_fill_cons (ψ := fun Z' => ind (Bad c Z'))]; exact fill_head R sp h₀
    · exact le_self_add
    · refine (fill_other R sp nh fun d i u e k => ?_).trans ?_
      · obtain ⟨a, o⟩ := Option.ne_none_iff_exists'.1 (h₃ u d k); exact nl d i a e o
      · gcongr; exact_mod_cast le_add_self.trans h₀
  · split_ifs with i; · exact le_self_add
    simpa [mt (h₂ u) i] using fill_head (u := u) R sp h₀
  · exact le_self_add
theorem real_le {p : Prog _ (Both c) α} (hp : Law.Calls (marks T) p n) {φ : α → ℝ≥0∞} (one : ∀ a, φ a ≤ 1) :
    out (hash β) (p.via (reply β c)) (fun _ => none) φ ≤
      out (late β c) p (fun _ => none, fun _ => none, fun _ => none) φ + (n + T.card : ℕ) * ((n + T.card : ℕ) * g) := by
  have zero : seeds c (fun _ => none) = 0 := by simp [seeds, Has, Laned]
  let s : List U × St c := (T.toList, fun _ => none, fun _ => none, fun _ => none)
  have pot := mean_lawWith_le_calls (Ψ := fun s => filled β c s fun t => ind (Bad c t.2.1)) (fine_step (β := β) R T (N := n + T.card))
    (fun x s k _ => bad_step R sp T x s k) hp hp (s := s) ⟨by simp [s, zero, add_comm], by simp [s], by simp [s, Has]⟩
  have start := fill_bad R sp (Z := fun _ => none) (l := T.toList) (N := n + T.card) (by simp [zero])
  rw [ind_neg (by simp [Bad, Has]), zero_add, Finset.length_toList] at start
  have only := fill_ind β c (I := fun _ Z => ∀ s, (∀ u, c.head u ≠ s) → Z s = none) (Z := fun _ => none) (fun _ _ => rfl)
    (fun u _ Z h r hr s hs => by
      rcases mem_hash β hr with ⟨o, -⟩ | ⟨o, -⟩ <;> rw [o]; exacts [h s hs, (setAt_ne _ _ (hs u).symm).trans (h s hs)]) T.toList
  rw [← fill_silent β c _ _ T.toList]
  refine (mean_mono _ fun Z hZ => until_bad R one p (fun _ => none) Z (fun _ => none) Z (or_iff_not_imp_left.2 fun b =>
    ⟨b, fun y => only Z hZ _ fun u => R.hp u y, fun u d i _ => only Z hZ _ fun u => R.hl u _, fun _ _ _ => rfl, fun _ _ => rfl,
      nofun⟩)).trans ((early_run β c (fun a t => φ a + ind (Bad c t.2.1)) p s).trans_le ?_)
  simp only [filled, mean_add, mean_const] at pot ⊢
  refine add_le_add (le_of_eq ?_) (pot.trans ((add_le_add_left start _).trans_eq (by rw [← add_mul, add_comm, Nat.cast_add n])))
  rw [out, ← lawWith_abs (h := listed β c) (h' := late β c) Prod.snd (fun x s => by
    simp only [listed, PMF.map_comp]; exact PMF.map_id _) p s, mean_map]
omit R sp

theorem chains : Chains := by
  intro S U P D B m c β γ h
  refine ⟨fun T n => ?_, fun s K => ?_, ?_⟩
  · obtain ⟨v, -⟩ := β.support_nonempty
    have pos : 0 ≤ γ := ENNReal.toReal_nonneg.trans (h.2 (c.seed v))
    have le (p : Prog _ (Both c) Prop) (hp : Law.Calls (marks T) p n) : (Env.random fun _ => β).Pr ((c.bridge β).real p) ≤
        (Env.random (c.laws β)).Pr ((c.bridge β).ideal p) + (n + T.card) ^ 2 * γ := by
      rw [real_eq, chain_ideal_eq]
      refine toReal_le_add_ofReal (mean_ne_top _ fun _ => ind_le_one _) (by positivity) ((real_le (roles h)
        (fun d => (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) pos).2 (h.2 d)) T hp ind_le_one).trans_eq ?_)
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ← Nat.cast_add, ENNReal.ofReal_natCast, sq, mul_assoc]
    intro p hp
    replace hp : Law.Calls (marks T) p n := hp
    have flip := le (Not <$> p) (Law.calls_map.2 hp)
    have e : (c.bridge β).ideal (Not <$> p) = Not <$> (c.bridge β).ideal p := by
      simp only [Bridge.ideal, aside, serve_map, Functor.map_map]
    rw [e, Bridge.real, via_map, Env.pr_not, Env.pr_not] at flip
    exact abs_sub_le_iff.2 ⟨by linarith [le p hp], by unfold Bridge.real; linarith⟩
  · simp only [Chain.bridge]
    split_ifs <;> exact ((Prog.Calls.call_one _).map).law
  · rintro (u | y)
    exacts [⟨rfl, m.succ_pos, fun v => (Vrf.Asked.plain_each (V := fun _ => B) (a := 1) (f := fun i => call (c.lane (c.seed v, i)))
      fun _ => Vrf.Asked.plain_call _).mono (Nat.mul_one m).le⟩,
      ⟨rfl, m.succ_pos, fun _ => trivial⟩]
end VrfRefine.Raw.Proof
