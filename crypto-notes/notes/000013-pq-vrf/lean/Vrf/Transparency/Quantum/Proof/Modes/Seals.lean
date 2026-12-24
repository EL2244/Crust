import Vrf.Transparency.Quantum.Proof.Modes.Loads
import Vrf.Transparency.Quantum.Statement.Modes
import Vrf.Select.Main
import Vrf.Symmetric.Ideal.Proof.Games
/-! # Keyed calls of many users at hashed points: the gap

The permutation is drawn so that it sends `v₀ + A k` to `w₀ - B k` for the key `k` of the user `u₀`. -/
noncomputable section
namespace Vrf.Transparency.Post.Seal
open Classical Common Vrf.Core Vrf.Qrom Fintype Function
open Vrf.Symmetric.Ideal (counted_serve potential mean_fixed mean_fixed_sample mean_fixed_map law_map_true tabled)
open Quantum (Tabled)
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {F K Us Pl Z G Q α β : Type} [AddCommGroup F] [Fintype F] [AddCommGroup K] [Fintype K] [Fintype Us] {r : ℕ}
  {V : Z → Type} {RG : G → Type} {R : Q → Type}

inductive Ask (F K Us Pl Z G : Type) | perm (x : Bool × F) | test (k : K) | side (c : Z ⊕ G) | seal (u : Us) (x : Pl)
abbrev Ask.Reply (r : ℕ) (V : Z → Type) (RG : G → Type) : Ask F K Us Pl Z G → Type
  | .perm _ => F | .test _ => Bool | .side c => Two V RG c | .seal .. => Fin r → F
def Ask.mark : Ask F K Us Pl Z G → Bool | .seal .. => false | _ => true
def Ask.onP : Ask F K Us Pl Z G → Bool | .perm _ | .test _ => true | _ => false
def Ask.onH (o : Z → Bool) : Ask F K Us Pl Z G → Bool | .side (.inl z) => o z | .seal .. => true | _ => false
def Ask.req : Ask F K Us Pl Z G → Bool | .seal .. => true | _ => false
variable (A B : K →+ F) (u₀ : Us) (v₀ w₀ : F) (pl : Pl → Z) (read : (z : Z) → V z → Fin r → F)
def owner (side : (z : Z ⊕ G) → Prog Q R (Two V RG z)) (perm : Bool × F → Prog Q R F) (fresh : Us → (Fin r → F) → Prog Q R (Fin r → F))
    (test : K → Prog Q R Bool) : (c : Ask F K Us Pl Z G) → List (Entry F Us Pl r) → Prog Q R (c.Reply r V RG × List (Entry F Us Pl r))
  | .perm x, s => (·, s) <$> perm x
  | .test k, s => (·, s) <$> test k
  | .side z, s => (·, s) <$> side z
  | .seal u x, s => match s.find? (·.2.1 = x) with
    | some e => pure (e.2.2.2, s)
    | none => do let v ← read _ <$> side (.inl (pl x)); let y ← fresh u v; pure (y, s ++ [(u, x, v, y)])
def coin : Prog Q R (Fin r → F) := .draw (unif (∀ _ : Fin r, F)) .ret
def see (ok : Option (Us → K)) (k : K) : Bool := ok.any (· u₀ = k)
/-- The owner on a drawn permutation, with the keys or with uniform values. -/
def below (P : Equiv.Perm F) (ok : Option (Us → K)) := owner (G := G) pl read (R := Two V RG) call (fun x => pure (both P x))
  (fun u v => ok.elim coin fun k => pure fun i => P (v i + A (k u)) + B (k u)) fun k => pure (see u₀ ok k)
def shift (P : Equiv.Perm F) (y : F) : Equiv.Perm F := P.trans (.subRight y)
variable (p : Prog (Ask F K Us Pl Z G) (Ask.Reply r V RG) α)
def real : Prog (Z ⊕ G) (Two V RG) α := do
  let k ← sample (unif (Us → K)); let P ← sample (unif (Equiv.Perm F))
  Prod.fst <$> p.serve (below A B u₀ pl read (shift P (P (v₀ + A (k u₀)) + B (k u₀) - w₀)) (some k)) []
def idle : Prog (Z ⊕ G) (Two V RG) (α × List (Entry F Us Pl r)) := do
  let P ← sample (unif (Equiv.Perm F)); p.serve (below A B u₀ pl read P none) []

/-! ## The relay to the game of keyed calls -/
abbrev KProg (F K Us : Type) (V : Z → Type) (RG : G → Type) :=
  Prog (Keyed.Call (One F) (Us → K) K (Z ⊕ G)) (Keyed.Call.Reply (fun _ => Bool) (Two V RG))
def relay (c : Ask F K Us Pl Z G) (s : F × List (Entry F Us Pl r)) : KProg F K Us V RG (c.Reply r V RG × F × List (Entry F Us Pl r)) :=
  (fun x => (x.1, s.1, x.2)) <$> owner pl read (fun z => .ask (.side z) .ret)
    (fun | (true, a) => .ask (.fwd () a) fun b => .ret (b - s.1) | (false, b) => .ask (.inv () (b + s.1)) .ret)
    (fun u v => .ask (.keyed r fun i => ⟨(), fun k => v i + A (k u), fun k => B (k u) - s.1, fun _ => .refl _⟩) .ret) (fun k => .ask (.test k) .ret) c s.2
def head : KProg F K Us V RG F := .ask (.keyed 1 fun _ => ⟨(), fun k => v₀ + A (k u₀), fun k => B (k u₀) - w₀, fun _ => .refl _⟩) fun y => .ret (y 0)
def player : KProg F K Us V RG ((α × F × List (Entry F Us Pl r)) × F) :=
  head A B u₀ v₀ w₀ >>= fun y => (·, y) <$> p.serve (relay A B pl read) (y, [])
theorem relay_host (b : Bool) (P k y f) (s : List (Entry F Us Pl r)) :
    (p.serve (relay A B pl read) (y, s)).serve (Keyed.host (see u₀) b P k) ((f :: spread y s).map (logged A B)) =
      (fun x => ((x.1, y, x.2), (f :: spread y x.2).map (logged A B))) <$>
        p.serve (below A B u₀ pl read (shift (P ()) y) (if b then some k else none)) s := by
  rw [serve_serve_pair, show (((y, s), (f :: spread y s).map (logged A B)) : (F × List (Entry F Us Pl r)) × Keyed.Log (One F) (Us → K)) =
    (fun s : List (Entry F Us Pl r) => ((y, s), (f :: spread y s).map (logged A B))) s from rfl,
    ← serve_abs (h := below A B u₀ pl read (shift (P ()) y) (if b then some k else none))
      (fun s : List (Entry F Us Pl r) => ((y, s), (f :: spread y s).map (logged A B))) fun x e => ?_]
  · simp only [Functor.map_map]
  rcases x with ⟨_ | _, x⟩ | x | x | ⟨u, x⟩
  iterate 4 rfl
  simp only [relay, below, owner]
  split
  · rfl
  · refine congrArg (Prog.ask _) (funext fun h => ?_)
    cases b
    · refine congrArg (Prog.draw _) (funext fun y => ?_)
      show Prog.ret _ = Prog.ret _
      simp [logged, spread, List.map_ofFn, comp_def]
    · show Prog.ret _ = Prog.ret _
      simp [logged, spread, List.map_ofFn, comp_def, shift, add_sub_assoc, sub_add_eq_add_sub]
theorem mean_shift (φ : Equiv.Perm F → ℝ≥0∞) (y : F) :
    mean (unif (Unit → Equiv.Perm F)) (fun P => φ (shift (P ()) y)) = mean (unif _) φ :=
  mean_unif_congr ((Equiv.funUnique Unit _).trans (Equiv.mulLeft (Equiv.subRight y))) φ
theorem game_mean (g b) (φ : _ → ℝ≥0∞) : mean (fixed g (Keyed.game (unif (Us → K)) (see u₀) b (player A B u₀ v₀ w₀ pl read p))) φ =
    mean (unif (Us → K)) fun k => mean (unif (Unit → Equiv.Perm F)) fun P =>
      mean (if b then .pure (P () (v₀ + A (k u₀)) + B (k u₀) - w₀) else unif F) fun y =>
      mean (fixed g (p.serve (below A B u₀ pl read (shift (P ()) y) (if b then some k else none)) [])) fun x =>
        φ (((x.1, y, x.2), y), k, ((u₀, v₀, w₀, y) :: spread y x.2).map (logged A B)) := by
  refine (mean_bind ..).trans (mean_congr _ fun k _ => (mean_bind ..).trans ?_)
  refine (congrArg (mean · _) (by congr; exact Subsingleton.elim _ _)).trans (mean_congr _ fun P _ => ?_)
  have e (y) : mean (fixed g (((·, y) <$> p.serve (relay A B pl read) (y, [])).serve (Keyed.host (see u₀) b P k)
      [logged A B (u₀, v₀, w₀, y)] >>= fun a => pure (a.1, k, a.2))) φ =
      mean (fixed g (p.serve (below A B u₀ pl read (shift (P ()) y) (if b then some k else none)) [])) fun x =>
        φ (((x.1, y, x.2), y), k, ((u₀, v₀, w₀, y) :: spread y x.2).map (logged A B)) := by
    rw [Common.serve_map]
    erw [relay_host A B u₀ pl read p b P k y (u₀, v₀, w₀, y) []]
    simp only [bind_pure_comp, Functor.map_map, mean_fixed_map]
  cases b
  · rw [if_neg Bool.false_ne_true, ← mean_unif_congr (Equiv.funUnique (Fin 1) F)]
    exact (mean_bind ..).trans (mean_congr _ fun y _ => e (y 0))
  · rw [if_pos rfl, mean_pure, add_sub_assoc]; exact e _

/-! ## Counts -/
theorem relay_calls (c : Keyed.Call (One F) (Us → K) K (Z ⊕ G) → Bool) (hc : ∀ x, c (.side x) = false) (o : Ask F K Us Pl Z G → Bool)
    (h₁ : ∀ x u v, (c (.fwd u v)).toNat ≤ (o (.perm x)).toNat ∧ (c (.inv u v)).toNat ≤ (o (.perm x)).toNat)
    (h₂ : ∀ u x n r, (c (.keyed n r)).toNat ≤ (o (.seal u x)).toNat) (h₃ : ∀ x, (c (.test x)).toNat ≤ (o (.test x)).toNat)
    (x s) : Law.Calls c (relay (RG := RG) A B pl read x s) (o x).toNat := by
  refine Law.calls_map.2 ?_
  rcases x with ⟨_ | _, x⟩ | x | x | ⟨u, x⟩
  · exact ⟨(h₁ ..).2, fun _ => trivial⟩
  · exact ⟨(h₁ ..).1, fun _ => trivial⟩
  · exact ⟨h₃ _, fun _ => trivial⟩
  · exact ⟨by simp [hc], fun _ => trivial⟩
  · simp only [owner]
    split
    · trivial
    · exact ⟨by simp [hc], fun _ => ⟨by simpa [hc] using h₂ .., fun _ => trivial⟩⟩
variable {p} {q d h n : ℕ}
theorem player_counted (c : Counted Ask.mark Ask.onP 1 q d h p) :
    Counted (Keyed.Call.oracle fun _ => true) Keyed.Call.counted 1 q d h (player A B u₀ v₀ w₀ pl read p) := by
  have := counted_serve (host := fun _ => relay A B pl read) c (a' := Keyed.Call.oracle fun _ => true) (o' := Keyed.Call.counted) (fun _ x s hx => ?_)
    (fun _ => relay_calls A B pl read _ (fun _ => rfl) _ (fun _ _ _ => ⟨le_rfl, le_rfl⟩) (fun _ _ _ _ => le_rfl) fun _ => le_rfl)
    (n := 0) (pre := head A B u₀ v₀ w₀) ⟨le_rfl, fun _ => trivial⟩ fun y => (y, [])
  · rwa [Nat.zero_add] at this
  rcases x with ⟨_ | _, x⟩ | x | x | ⟨u, x⟩
  · exact ⟨.ask (.inv () _) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
  · exact ⟨.ask (.fwd () _) fun b => .ret (b - s.1), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
  · exact ⟨.ask (.test x) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
  · exact ⟨.ask (.side x) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
  · cases hx
theorem player_batches (c : Law.Calls Ask.req p n) : Law.Calls Keyed.Call.batch (player A B u₀ v₀ w₀ pl read p) (n + 1) :=
  ⟨Nat.le_add_left _ _, fun _ => Law.calls_map.2 (Modes.calls_serve
    (relay_calls A B pl read _ (fun _ => rfl) _ (fun _ _ _ => ⟨le_rfl, le_rfl⟩) (fun _ _ _ _ => le_rfl) fun _ => le_rfl) c _)⟩
variable {o : Z → Bool}
theorem idle_counted (c : Counted Ask.mark (Ask.onH o) 1 q d h p) : Select.Player (fun _ => true) o q d h (idle A B u₀ pl read p) := by
  have := counted_serve (host := fun P : Equiv.Perm F => below A B u₀ pl read P none) c
    (a' := Sum.elim all fun _ => true) (o' := Sum.elim o fun _ => false) (fun y x s hx => ?_) (fun y x s => ?_) (n := 0)
    (pre := sample (unif (Equiv.Perm F))) (fun _ _ => trivial) fun _ => []
  · simpa only [Select.Player, idle, _root_.map_bind, Functor.map_map, Nat.zero_add, id_map'] using this.map (·.1)
  · rcases x with x | x | (z | z) | ⟨u, x⟩
    iterate 2 exact ⟨pure _, trivial, rfl⟩
    · exact ⟨.ask (.inl z) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
    · exact ⟨.ask (.inr z) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
    · cases hx
  · rcases x with x | x | (z | z) | ⟨u, x⟩
    iterate 2 trivial
    iterate 2 exact ⟨le_rfl, fun _ => trivial⟩
    simp only [below, owner]
    split
    · trivial
    · exact ⟨Bool.toNat_le _, fun _ _ _ => trivial⟩
variable (p) in
theorem idle_reads (g : Table V) : Leaves (fun x => ∀ e ∈ x.2, e.2.2.1 = read _ (g (pl e.2.1))) (Select.given g (idle A B u₀ pl read p)) := by
  have key (P) (s : List (Entry F Us Pl r)) (hs : ∀ e ∈ s, e.2.2.1 = read _ (g (pl e.2.1))) :
      Leaves (fun x => ∀ e ∈ x.2, e.2.2.1 = read _ (g (pl e.2.1))) (Select.given g (p.serve (below A B u₀ pl read P none) s)) := by
    induction p generalizing s with
    | ret a => exact hs
    | draw l k ih => exact fun b => ih b s hs
    | ask x k ih =>
      rcases x with x | x | (z | z) | ⟨u, x⟩
      iterate 3 exact ih _ s hs
      · exact fun v => ih v s hs
      · simp only [Prog.serve, below, owner]
        split
        · exact ih _ s hs
        · exact fun y => ih _ (s ++ [(u, x, _, _)]) fun e he => (List.mem_append.1 he).elim (hs e) fun h => by rw [List.mem_singleton.1 h]
  exact fun P => key P [] (by simp)
variable {ν : (z : Z) → PMF (V z)} {E : Env G RG} [∀ z, Fintype (V z)]
theorem has_le (hp : Injective pl) (ho : ∀ x, o (pl x) ∧ (ν _).map (read (pl x)) = unif _) (hE : Whole E)
    (c : Counted Ask.mark (Ask.onH o) 1 q d h p) {t} (S : Set (Fin t → Fin r → F)) {ε : ℝ}
    (hS : mean (unif _) (fun v => ind (v ∈ S)) ≤ .ofReal ε) (h0 : 0 ≤ ε) :
    (beside (.random ν) E).Pr ((fun x => Has S x.2) <$> idle A B u₀ pl read p) ≤ work q d (h + 1 : ℕ) ^ t * ε := by
  refine Env.pr_le_ofReal _ (by unfold work; positivity) ?_
  by_cases z : Nonempty (Fin t → Z)
  swap
  · rw [law_map_true, mean_congr _ (g' := fun _ => 0) fun x _ => ind_neg fun ⟨e, _⟩ => z ⟨fun i => pl (e i).2.1⟩]; simp
  have := Select.tuples Unit Z G _ _ V RG ν (.pure ()) (fun _ => E) (fun _ => true) o t
    ⟨fun _ z => o z ∧ (ν z).map (read z) = unif _, fun _ => read, fun _ => unif _⟩ (fun _ => S)
    (fun _ => idle A B u₀ pl read p) (fun _ x => Has S x.2)
    (fun x => if h : Has S x.2 then fun i => pl (h.choose i).2.1 else z.some) q d h ε
    (fun _ z hz => ⟨hz.1, fun y => by rw [hz.2]⟩) (fun _ => ⟨Proof.whole_tabled hE _, idle_counted A B u₀ pl read c,
      fun g _ y hy hw => ?_⟩) ?_
  · rw [mean_pure] at this
    exact this.trans (le_of_eq (by push_cast; rfl))
  · obtain ⟨s, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨x, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    have rd := lawWith_leaves (idle_reads A B u₀ pl read p g) s x hr
    obtain ⟨a, b, c⟩ := hw.choose_spec
    rw [dif_pos hw]
    generalize hw.choose = u at a b c
    exact ⟨hp.comp b, fun i => ho _, (funext fun i => rd _ (a i) : (fun i => (u i).2.2.1) = _) ▸ c⟩
  · rw [mean_pure]
    refine le_trans (le_of_eq (tsum_congr fun y => congrArg (· * _) ?_)) hS
    simp [ENNReal.inv_pow]
theorem odd_le (g P) (hp : Law.Calls Ask.req p n) : mean (fixed g (p.serve (below A B u₀ pl read P none) [])) (fun x => ind (Odd B n x.2)) ≤
    ((r * n) ^ 2 : ℕ) * (Nat.card B.range / card F : ℝ≥0∞) := by
  set γ : ℝ≥0∞ := Nat.card B.range / card F
  let Ψ (m : ℕ) (s : List (Entry F Us Pl r)) := ind (¬ Apart B (outs s) ∨ n < s.length + m ∨ ¬ (s.map (·.2.1)).Nodup) +
    ((m * (r * (r * n)) : ℕ) : ℝ≥0∞) * γ
  have mono (m j s) : Ψ m s ≤ Ψ (m + j) s := add_le_add (ind_mono (Or.imp_right (Or.imp_left (by omega)))) (by gcongr; omega)
  refine (potential g (Inv := fun _ => True) (Ψ := Ψ) (φ := fun s => ind (Odd B n s)) (fun m s => le_add_right
    (ind_mono (Or.imp_right (Or.imp_left (by omega))))) (fun _ _ _ _ _ => trivial) (fun x s m _ => ?_) hp trivial).trans
    (by simp only [Ψ, outs, Apart]; simp; exact le_of_eq (by ring))
  rcases x with x | x | x | ⟨u, x⟩
  iterate 3 exact (mean_pure _ _).le.trans (mono ..)
  simp only [below, owner]
  split
  · exact (mean_pure _ _).le.trans (mono ..)
  rename_i ne
  by_cases big : n < s.length + (m + 1) ∨ ¬ (s.map (·.2.1)).Nodup
  · refine (mean_le _ fun y _ => ?_).trans (add_le_add (ind_pos (.inr big)).ge (le_refl _))
    exact add_le_add (ind_le_one _) (by gcongr; exact Nat.le_succ _)
  simp only [not_or, not_lt, not_not] at big
  refine (mean_bind ..).le.trans ((mean_mono _ (g' := fun y => ind (¬ Apart B (outs s ++ List.ofFn y)) + (m * (r * (r * n)) : ℕ) * γ)
    fun y _ => (mean_pure (y, s ++ [(u, x, read _ (g (.inl (pl x))), y)]) fun r => Ψ m r.2).le.trans
      (add_le_add_left (ind_mono ?_) _)).trans ?_)
  · rintro (u | u | u)
    · simpa [outs] using u
    · simp at u; omega
    · exact (u (by simp at ne; simpa [List.nodup_append, big.2] using fun a x b c h => ne x a b c h)).elim
  · rw [mean_add_const]
    refine (add_le_add_left (apart_le B r (outs s)) _).trans ?_
    rw [add_assoc, ← add_mul, ← Nat.cast_add]
    refine add_le_add (ind_mono .inl) ?_
    have : (outs s).length = s.length * r := by simp [outs, List.length_flatMap]
    have : s.length * r + r ≤ r * n := by nlinarith
    show _ ≤ (((m + 1) * (r * (r * n)) : ℕ) : ℝ≥0∞) * γ
    gcongr; nlinarith

section
variable (p : Prog (Ask F K Us Pl Z G) (Ask.Reply r V RG) Prop) (g : Table (Two V RG))
abbrev game (b : Bool) := Keyed.game (unif (Us → K)) (see u₀) b (player A B u₀ v₀ w₀ pl read p)
theorem real_eq : fixed g ((fun x => x.1.1.1) <$> game A B u₀ v₀ w₀ pl read p true) True = fixed g (real A B u₀ v₀ w₀ pl read p) True := by
  simp only [← mean_ind_true, mean_fixed_map, game_mean, real, mean_fixed_sample, if_true, mean_pure]
  exact mean_congr _ fun k _ => mean_unif_congr (Equiv.funUnique Unit _) fun P => mean (fixed g (p.serve (below A B u₀ pl read
    (shift P (P (v₀ + A (k u₀)) + B (k u₀) - w₀)) (some k)) [])) fun x => ind x.1
theorem idl (φ : _ → _ → _ → ℝ≥0∞) : (mean (unif (Us → K)) fun k => mean (unif (Unit → Equiv.Perm F)) fun P => mean (unif F) fun y =>
    mean (fixed g (p.serve (below A B u₀ pl read (shift (P ()) y) none) [])) (φ k y)) = mean (unif F) fun y =>
    mean (fixed g (idle A B u₀ pl read p)) fun x => mean (unif (Us → K)) fun k => φ k y x := by
  simp only [idle, mean_fixed_sample]
  conv_lhs => enter [2, k]; rw [mean_comm]
  rw [mean_comm]
  refine mean_congr _ fun y _ => ?_
  rw [mean_comm, ← mean_shift _ y]
  exact mean_congr _ fun P _ => mean_comm ..
theorem idle_eq : fixed g ((fun x => x.1.1.1) <$> game A B u₀ v₀ w₀ pl read p false) True = fixed g (Prod.fst <$> idle A B u₀ pl read p) True := by
  simp only [← mean_ind_true, mean_fixed_map, game_mean, Bool.false_eq_true, if_false]
  rw [idl A B u₀ pl read p g fun _ _ x => ind x.1]; simp only [mean_const]
def events (μ n : ℕ) : Fin 6 → List (Entry F Us Pl r) → Prop :=
  ![Odd B n, Has (Crowd A (μ + 1)), Has (Near A v₀ μ), Has Twin, Has (Hit v₀), Has (Inner A)]
theorem bad_fixed {μ : ℕ} {ε : ℝ} (hA : (μ : ℝ) / Nat.card A.range ≤ ε) (hB : 2 / (Nat.card B.range : ℝ) ≤ ε) :
    fixed g ((fun x => Keyed.Bad (unif _) (r * n + 1) ε x.2.1 x.2.2) <$> game A B u₀ v₀ w₀ pl read p false) True ≤
      ∑ i, fixed g ((fun x => events A B v₀ μ n i x.2) <$> idle A B u₀ pl read p) True + (r * n + 1 : ℕ) * .ofReal ε := by
  simp only [← mean_ind_true, mean_fixed_map, game_mean, Bool.false_eq_true, if_false, ← mean_sum]
  rw [idl A B u₀ pl read p g fun k y x => ind (Keyed.Bad (unif _) (r * n + 1) ε k (((u₀, v₀, w₀, y) :: spread y x.2).map (logged A B))),
    ← mean_add_const]
  refine mean_le _ fun y _ => mean_mono _ fun x _ => (bad_le hA hB u₀ v₀ w₀ y x.2).trans (le_of_eq ?_)
  rw [Fin.sum_univ_six]; rfl
theorem bad_pr {E : Env _ (Two V RG)} (tab : Tabled E fun _ => true) {μ : ℕ} {ε : ℝ} (ε0 : 0 ≤ ε) (hA : (μ : ℝ) / Nat.card A.range ≤ ε)
    (hB : 2 / (Nat.card B.range : ℝ) ≤ ε) :
    E.Pr ((fun x => Keyed.Bad (unif _) (r * n + 1) ε x.2.1 x.2.2) <$> game A B u₀ v₀ w₀ pl read p false) ≤
      ∑ i, E.Pr ((fun x => events A B v₀ μ n i x.2) <$> idle A B u₀ pl read p) + (r * n + 1 : ℕ) * ε := by
  have f := bad_fixed A B u₀ v₀ w₀ pl read p (n := n) (hA := hA) (hB := hB)
  generalize (fun x => Keyed.Bad (unif _) (r * n + 1) ε x.2.1 x.2.2) <$> game A B u₀ v₀ w₀ pl read p false = a at f ⊢
  generalize he : (fun i => (fun x => events A B v₀ μ n i x.2) <$> idle A B u₀ pl read p) = b
  simp only [congrFun he] at f ⊢
  have := Proof.linear Finset.univ (fun i : Option (Fin 6) => i.elim 1 fun _ => -1) (fun i => i.elim a b) ((r * n + 1 : ℕ) * ε) tab fun g => by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun _ _ => PMF.apply_ne_top _ _,
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top⟩) (f g)
    rw [ENNReal.toReal_add (ENNReal.sum_ne_top.2 fun _ _ => PMF.apply_ne_top _ _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      ENNReal.ofReal_ne_top), ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, ENNReal.toReal_mul, ENNReal.toReal_ofReal ε0,
      ENNReal.toReal_natCast] at this
    simp only [Fintype.sum_option, Option.elim, one_mul, neg_mul, Finset.sum_neg_distrib, Env.Pr, Env.law_fixed]
    linarith
  simp only [Fintype.sum_option, Option.elim, one_mul, neg_mul, Finset.sum_neg_distrib] at this
  linarith
end
theorem test_le {μ : ℕ} (x : K) : mass (unif (Us → K)) {s | see u₀ (some s) x ≠ see u₀ none x} ≤
    max ((μ : ℝ) / Nat.card A.range) (2 / Nat.card B.range) := by
  have := share (.id K) u₀ x
  rw [mean_ind] at this
  refine le_trans (le_of_eq (by simp [see, mass])) (this.trans (le_max_of_le_right ?_))
  have : Nat.card B.range ≤ Nat.card (AddMonoidHom.id K).range := (Nat.card_le_card_of_surjective _ B.rangeRestrict_surjective).trans
    (Nat.card_le_card_of_injective _ (AddMonoidHom.rangeRestrict_injective_iff.2 injective_id))
  rw [if_pos ⟨x, rfl⟩, div_le_div_iff₀ (range_pos _) (range_pos _)]
  have : (Nat.card B.range : ℝ) ≤ _ := Nat.cast_le.2 this
  linarith [range_pos B]
theorem events_le (hp : Injective pl) (ho : ∀ x, o (pl x) ∧ (ν _).map (read (pl x)) = unif _) (hE : Whole E)
    (c' : Counted Ask.mark (Ask.onH o) 1 q d h p) (hn : Law.Calls Ask.req p n) (μ : ℕ) :
    let W' := work q d (h + 1 : ℕ); let a : ℝ := Nat.card A.range; let M : ℝ := card F
    ∑ i, (beside (.random ν) E).Pr ((fun x => events A B v₀ μ n i x.2) <$> idle A B u₀ pl read p) ≤
      (r * n) ^ 2 * (Nat.card B.range / M) + W' * (r ^ 2 * W' * (a / M)) ^ μ +
        (r * W' * (a / M)) ^ μ + (r * W') ^ 2 / M + r * W' / M + r ^ 2 * W' * (a / M) := by
  intro W' a M
  have a0 := range_pos A
  have M0 : (0 : ℝ) < M := by simp only [M]; exact_mod_cast card_pos
  have δ : (Nat.card A.range / card F : ℝ≥0∞) = .ofReal (a / M) := by
    rw [ENNReal.ofReal_div_of_pos M0, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have δ' : (card F : ℝ≥0∞)⁻¹ = .ofReal (1 / M) := by rw [one_div, ENNReal.ofReal_inv_of_pos M0, ENNReal.ofReal_natCast]
  have conv (i j : ℕ) (x : ℝ) : ((r : ℝ≥0∞) ^ i * .ofReal x) ^ j ≤ .ofReal ((r ^ i * max x 0) ^ j) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
    gcongr; exact le_max_left ..
  have m1 : max (a / M) 0 = a / M := max_eq_left (by positivity)
  have m2 : max (1 / M) 0 = 1 / M := max_eq_left (by positivity)
  rw [Fin.sum_univ_six]
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_) ?_
  · refine Symmetric.Ideal.one_le (tabled hE) (by positivity) fun g => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos M0, ← Nat.cast_mul, ← Nat.cast_pow]
    simp only [M, ENNReal.ofReal_natCast, ← mean_ind_true, idle, mean_fixed_sample, mean_fixed_map]
    exact mean_le _ fun P _ => odd_le A B u₀ pl read g P hn
  · exact (has_le A B u₀ pl read hp ho hE c' _ ((crowd_mass (A := A) μ).trans (δ ▸ conv ..)) (by positivity)).trans_eq (by rw [m1]; ring)
  · exact (has_le A B u₀ pl read hp ho hE c' _ ((near_mass (A := A) v₀ μ).trans (by rw [δ, ← pow_one (r : ℝ≥0∞)]; exact conv ..))
      (by positivity)).trans_eq (by rw [m1]; ring)
  · exact (has_le A B u₀ pl read hp ho hE c' _ (twin_mass.trans (δ' ▸ conv ..)) (by positivity)).trans_eq (by rw [m2]; ring)
  · exact (has_le A B u₀ pl read hp ho hE c' _ ((hit_mass v₀).trans (by rw [δ', ← pow_one (r : ℝ≥0∞)]; exact conv ..))
      (by positivity)).trans_eq (by rw [m2]; ring)
  · exact (has_le A B u₀ pl read hp ho hE c' _ ((inner_mass (A := A)).trans (δ ▸ conv ..)) (by positivity)).trans_eq (by rw [m1]; ring)
/-- The real game and the game with no key. -/
theorem gap {p : Prog (Ask F K Us Pl Z G) (Ask.Reply r V RG) Prop} (hp : Injective pl) (ho : ∀ x, o (pl x) ∧ (ν _).map (read (pl x)) = unif _)
    (hE : Whole E) {q' d' h'} (c : Counted Ask.mark Ask.onP 1 q d h p) (c' : Counted Ask.mark (Ask.onH o) 1 q' d' h' p)
    (hn : Law.Calls Ask.req p n) (μ : ℕ) :
    |(beside (.random ν) E).Pr (real A B u₀ v₀ w₀ pl read p) - (beside (.random ν) E).Pr (Prod.fst <$> idle A B u₀ pl read p)| ≤
      keyedBound r μ n (Nat.card A.range) (Nat.card B.range) (card F) (work q (max d (n + 1 : ℕ)) h) (work q' d' (h' + 1 : ℕ)) := by
  simp only [keyedBound]
  set ε := max ((μ : ℝ) / Nat.card A.range) (2 / Nat.card B.range)
  have tab : Tabled (beside (.random ν) E) fun _ => true := tabled hE
  have ε0 : 0 ≤ ε := le_max_of_le_right (by positivity)
  have k := Keyed.inGames.2 Unit _ K (Z ⊕ G) _ (One F) _ _ (unif _) (see u₀) _ (fun _ => true) _ q d h (n + 1) (r * n + 1) ε ε
    (fun x => x.1.1.1) tab ε0 (test_le A B u₀) (player_counted A B u₀ v₀ w₀ pl read c) (player_batches A B u₀ v₀ w₀ pl read hn)
  have ch (b) (T) : Keyed.chance (unif _) (see u₀) (beside (.random ν) E) b (player A B u₀ v₀ w₀ pl read p) T =
      (beside (.random ν) E).Pr (T <$> game A B u₀ v₀ w₀ pl read p b) := by rw [Env.Pr, law_map_true, mean_ind]; rfl
  rw [ch, ch, ch, Proof.pr_eq tab (real_eq A B u₀ v₀ w₀ pl read p), Proof.pr_eq tab (idle_eq A B u₀ v₀ w₀ pl read p)] at k
  have b := bad_pr A B u₀ v₀ w₀ pl read p (n := n) tab ε0 (le_max_left ..) (le_max_right ..)
  have e := events_le A B u₀ v₀ pl read hp ho hE c' hn μ
  have z : √(work q (max d (n + 1 : ℕ)) h * (ε - 2 * ε)) = 0 :=
    Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith))
  simp only [z] at k
  refine k.trans ((add_le_add_right (b.trans (add_le_add_left e _)) _).trans (le_of_eq ?_))
  push_cast; ring
end Vrf.Transparency.Post.Seal
