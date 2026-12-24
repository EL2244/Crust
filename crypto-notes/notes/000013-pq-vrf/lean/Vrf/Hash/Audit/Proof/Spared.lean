import Vrf.Hash.Audit.Proof.Salted
import Vrf.Hash.Audit.Statement.Spared
/-! Bias under the hashed salt: fix the narrow hash first, so that the trees cost no call. -/
noncomputable section
namespace Vrf.Hash.Audit.Salted
open Classical Common Vrf.Core Function
open Quantum.Textbook (Program pr random)
open Vrf.Hash.Bias (reads)
variable {X Msg α : Type} {k : Kind} {n : ℕ} (e : Pt k Node Msg ↪ X)

abbrev Thin := Node × Addr × Node
def spot (x : X) : Option Thin :=
  if h : ∃ u : Thin, e (.narrow u.1 u.2.1 u.2.2) = x then some h.choose else none
theorem spot_names : Bias.Names (spot e) := fun x x' i a b => by
  have t {z} (c : spot e z = some i) : e (.narrow i.1 i.2.1 i.2.2) = z := by
    unfold spot at c; split at c
    · cases c; exact Exists.choose_spec ‹∃ u : Thin, _›
    · cases c
  exact (t a).symm.trans (t b)
theorem spot_none {x} (h : outside e x = true) : spot e x = none :=
  dif_neg fun ⟨_, t⟩ => of_decide_eq_true h ⟨_, _, _, t⟩
theorem spot_some {x} (h : outside e x = false) : ∃ u, spot e x = some u := by
  obtain ⟨s, a, y, t⟩ := not_not.1 (of_decide_eq_false h)
  exact ⟨_, dif_pos ⟨(s, a, y), t⟩⟩
attribute [irreducible] spot
theorem outside_wide (p) : outside e (e (.wide p)) = true := decide_eq_true fun ⟨_, _, _, t⟩ => by cases e.injective t
theorem outside_heads (v) : outside e (e (.heads v)) = true := decide_eq_true fun ⟨_, _, _, t⟩ => by cases e.injective t
theorem outside_narrow (s a y) : outside e (e (.narrow s a y)) = false := decide_eq_false fun t => t ⟨_, _, _, rfl⟩
variable (T : Thin → Node)
abbrev laid : X → Program X Node Node := reads fun x => (spot e x).map T
theorem laid_outside {x} (h : outside e x = true) : laid e T x = call x := by simp only [laid, reads, spot_none e h]; rfl
theorem calls_laid {p : Program X Node α} {w} (h : Law.Calls (outside e) p w) : Law.Calls All (p.via (laid e T)) w := by
  induction p generalizing w with
  | ret a => trivial
  | draw q c ih => exact fun b hb => ih b (h b hb)
  | ask x c ih =>
    obtain ⟨a, b⟩ := h
    show Law.Calls All (laid e T x >>= fun r => (c r).via (laid e T)) w
    cases t : outside e x with
    | true =>
      rw [laid_outside e T t]
      rw [t] at a b
      exact ⟨a, fun r => ih r (b r)⟩
    | false =>
      obtain ⟨u, hu⟩ := spot_some e t
      have : laid e T x = pure (T u) := by simp only [laid, reads, hu]; rfl
      rw [this]
      rw [t] at b
      exact ih _ (b _)
/-- Programs that the fixed narrow hash leaves as they are. -/
def kept : Cost (Prog X (Nodes X)) :=
  ⟨fun p _ => p.via (laid e T) = p, fun _ => rfl, fun h t => by rw [via_bind, h]; exact congrArg _ (funext t), fun h _ => h⟩
theorem kept_at {p} (h : outside e (e p) = true) : (oracle e p).via (laid e T) = oracle e p :=
  (via_call ..).trans (laid_outside e T h)
theorem kept_head (ρ p x) : (head (oracle e) ρ p x).via (laid e T) = head (oracle e) ρ p x := by
  cases k
  · exact kept_at e T (outside_wide ..)
  · exact (kept e T).walk (a := 1) (fun _ _ => kept_at e T (outside_wide ..)) _ _
theorem kept_near (σ : Word k Msg n) : (near e σ).via (laid e T) = near e σ := by
  simp only [near, direct, reaches, via_map, via_each, via_bind, via_ite, via_pure, kept_head,
    kept_at e T (outside_heads ..), out, kept_at e T (outside_wide ..)]
theorem near_le {W} {B : Program X Node (Word k Msg n)} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ T, Bias.shows (near e) W (B.via (laid e T)) ≤ b) : Bias.shows (near e) W B ≤ b := by
  rw [Bias.shows, random, ← Bias.fill_all (spot_names e) _ fun _ _ _ => rfl, Bias.pr_le_iff hb, mean_bind]
  refine mean_le _ fun T _ => ?_
  rw [← Bias.lazy_reads]
  have := h T
  rw [Bias.shows, Bias.pr_le_iff hb] at this
  rw [via_bind, funext (kept_near e T)]
  exact this
theorem outside_audit (ρ v s) : Law.Calls (outside e) (audit (oracle e) ρ v s) 0 := by
  let C := Cost.calls (Nodes X) (outside e)
  have t a x : C.le (th (oracle e) s a x) 0 := C.map _ ⟨by rw [outside_narrow]; rfl, fun _ => trivial⟩
  exact C.map _ (C.mono (C.node (par := par (th (oracle e) s) join k.h) (leaf := leaf (th (oracle e) s) k.h v) (a := 0) (b := 0)
    (fun _ _ _ _ => t ..) (fun _ => t ..) k.h 0) (by omega))
theorem fewer {o : X → Bool} {p : Program X Node α} {q} (h : Law.Calls All p q) : Law.Calls o p q := by
  induction p generalizing q with
  | ret a => trivial
  | draw d c ih => exact fun b hb => ih b (h b hb)
  | ask x c ih =>
    exact ⟨(Bool.toNat_le _).trans h.1, fun r => Law.calls_mono (ih r (h.2 r)) (Nat.sub_le_sub_left (Bool.toNat_le _) _)⟩
theorem spared : Spared := fun X Msg _ k e n W ε A q w h0 hW hA hw => by
  intro N
  let C := Cost.calls (Nodes X) All
  have o x : C.le (oracle e x) 1 := calls_call (R := Nodes X) All (e x)
  have t s a x : C.le (th (oracle e) s a x) 1 := C.map _ (o _)
  have p : 2 ^ k.h - 1 ≤ 2 ^ k.h := Nat.sub_le ..
  have c₁ : Law.Calls All (audited e A) (q + (1 + 2 * 2 ^ k.h)) := calls_seq hA fun a => C.bind_pure (C.bind (o _) fun s => C.map _
    (C.mono (C.node (par := par (th (oracle e) s) join k.h) (leaf := leaf (th (oracle e) s) k.h a.2.1) (a := 1) (b := 1)
      (fun _ _ _ _ => t ..) (fun _ => t ..) k.h 0) (by omega)))
  have c₂ : Law.Calls All (audited e A >>= second e) (q + (1 + 2 * 2 ^ k.h) + (n * (k.L + (k.h + 1)) + 2 * 2 ^ k.h)) :=
    calls_seq c₁ fun σ => calls_seq (cost_each C fun j => C.bind (cost_head C o ..) fun _ => C.map _ (calls_accepts (at' e _) _ ..))
      fun y => C.map _ (C.mono (C.siblings (par := par (th (oracle e) σ.1.2.1) join k.h) (leaf := leaf (th (oracle e) σ.1.2.1) k.h σ.2.1)
        (a := 1) (b := 1) (fun _ _ _ _ => t ..) (fun _ => t ..) k.h _) (by omega))
  have c₃ {u} (hu : Law.Calls (outside e) A u) : Law.Calls (outside e) (audited e A) (u + (1 + 0)) := calls_seq hu fun a =>
    (Cost.calls (Nodes X) (outside e)).bind_pure
      (calls_seq (calls_call (R := Nodes X) (outside e) (e _)) fun s => outside_audit e ..)
  have hq : Law.Calls (outside e) A q := fewer hA
  have hm : Law.Calls (outside e) A (min w q) := by
    rcases le_total w q with l | l
    · rw [min_eq_left l]; exact hw
    · rw [min_eq_right l]; exact hq
  have a₀ := (Bias.main.1 X Node _ _ (Word k Msg n) (paths e) (near e) W _ _ ε (paths_ok e) (checks e) h0
    fun pk => ⟨(hW pk).1, by convert (hW pk).2⟩).1
  have a₁ T := a₀ _ _ (calls_laid e T (c₃ hm))
  have a := near_le e (W := W) (B := audited e A) ((Bias.pr_pos ..).trans (a₁ fun _ => 0)) a₁
  refine (shows_le e A W).trans ((add_le_add a (twice_rom e c₂)).trans ?_)
  rw [Bias.card_node]
  have b : (0 : ℝ) ≤ n * k.h := by positivity
  have b' : (0 : ℝ) ≤ n * k.L := by positivity
  have b'' : (0 : ℝ) ≤ n := by positivity
  have d : (0 : ℝ) ≤ 2 ^ k.h := by positivity
  have d' : (0 : ℝ) ≤ k.h := by positivity
  have m₁ : ((min w q : ℕ) : ℝ) ≤ w := by exact_mod_cast min_le_left w q
  have m₂ : ((min w q : ℕ) : ℝ) ≤ q := by exact_mod_cast min_le_right w q
  set N₁ : ℝ := ((min w q + (1 + 0) : ℕ) : ℝ) + (n * (k.L + 2) : ℕ) with e₁
  set N₂ : ℝ := ((q + (1 + 2 * 2 ^ k.h) + (n * (k.L + (k.h + 1)) + 2 * 2 ^ k.h) : ℕ) : ℝ) + 1 with e₂
  have f₁ : N₁ = (min w q : ℕ) + 1 + n * (k.L + 2) := by
    rw [e₁, Nat.cast_add, Nat.cast_mul, Nat.cast_add k.L]; norm_num
  have l₀ : N₁ ≤ w + 1 + n * (k.L + 2) := by rw [f₁]; linarith
  have l₁ : N₁ ≤ N := by simp only [f₁, N, pow_add]; nlinarith
  have l₂ : N₂ + 2 * (k.h + 1) ≤ N := by simp only [e₂, N, pow_add]; push_cast; nlinarith
  have s₁ : N₁ ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by positivity) l₁ 2
  have s₂ : N₂ ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  calc _ = N₁ * ε + (N₂ + 2 * (k.h + 1)) / 2 ^ 128 + ((2 ^ k.h + 1) * N₁ ^ 2 + N₂ ^ 2) / 2 ^ 256 := by ring
    _ ≤ (w + 1 + n * (k.L + 2)) * ε + N / 2 ^ 128 + ((2 ^ k.h + 1) * N ^ 2 + N ^ 2) / 2 ^ 256 := by gcongr
    _ = _ := by ring
theorem sparedPage : SparedPage := fun X Msg _ e W ε A q w h0 hW hA hw hq => by
  refine (spared X Msg _ e 1 W ε A q w h0 hW hA hw).trans ?_
  have : (q : ℝ) ≤ 2 ^ 99 := by exact_mod_cast hq
  have q0 : (0 : ℝ) ≤ q := by positivity
  simp only [Kind.h, Kind.L]; push_cast
  have u : (q + 2 ^ 22 + 1 * (1 + 20 + 2) + 2 * 20 + 4 : ℝ) ≤ 2 ^ 99 + 2 ^ 23 := by linarith
  have v : (q + 2 ^ 22 + 1 * (1 + 20 + 2) + 2 * 20 + 4 : ℝ) ^ 2 ≤ (2 ^ 99 + 2 ^ 23) ^ 2 := by gcongr
  norm_num at u v ⊢
  linarith
end Vrf.Hash.Audit.Salted
