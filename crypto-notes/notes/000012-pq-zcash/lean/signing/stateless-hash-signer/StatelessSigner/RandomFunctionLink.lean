import StatelessSigner.FiniteRangeInterface
import StatelessSigner.RandomFunctionGame
import HashSignerSecurity.CoverLemma
/-! The forgery game of the scheme with random functions, and its reduction to the abstract game. -/
open Finset BigOperators
namespace HashSigs
theorem run_map {Q A B : Type} (φ : A → B) (adv : List (Q × B) → Q) (ans : List (Q × A) → Q → A)
    (ans' : List (Q × B) → Q → B) (n : ℕ)
    (h : ∀ θ q, ans' (θ.map (Prod.map id φ)) q = φ (ans θ q)) :
    run adv ans' n = (run (fun θ => adv (θ.map (Prod.map id φ))) ans n).map (Prod.map id φ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run, ih, List.map_cons, h]; rfl
theorem asked_map {Q A B : Type} (φ : A → B) (θ : List (Q × A)) (q) :
    asked (θ.map (Prod.map id φ)) q ↔ asked θ q := by
  simp only [asked, List.mem_map]
  exact ⟨fun ⟨_, ⟨_, a⟩, h, e⟩ => ⟨a, by cases e; exact h⟩, fun ⟨a, h⟩ => ⟨_, _, h, rfl⟩⟩
theorem pr_le {Ω : Type} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) : pr E ≤ pr F := by
  refine Finset.expect_le_expect fun ω _ => ?_
  split_ifs with a b
  · rfl
  · exact absurd (h ω a) b
  · norm_num
  · rfl

theorem pr_le' {Ω : Type} {i j : Fintype Ω} {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    @pr Ω i E ≤ @pr Ω j F := by
  obtain rfl := Subsingleton.elim i j; exact pr_le h

namespace Par
open RandomFunctionGame
variable {Γ Val Out Y : Type} (π : Par Γ Val Out Y) (U Seed K P O M R Msg : Type)
abbrev ty : Ty := ⟨U, Seed, K, P, O, M, R, Msg, π.AdF, π.SecF, Val, Out⟩
variable {U Seed K P O M R Msg} [Inhabited Γ] [Inhabited Val] (mk : List Val → Msg)
local notation "t" => π.ty U Seed K P O M R Msg
noncomputable def HW (w : World t) (p : P) (T : Addr Γ) (x : List Val) : Out := w.H (p, π.code T, mk x)
def H8W (w : World t) (p : P) (r : R) (vk : Out) (m : M) : Out := w.H8 (p, r, vk, m)
noncomputable def vkW (w : World t) (u : U) : Out := π.vkOf (π.HW mk w) (w.P u) (π.extS (w.S u))
noncomputable def signW (w : World t) (u : U) (o : O) (m : M) : Option (P × R × π.Body) :=
  π.sign (π.HW mk w) (π.H8W w) (w.P u) (π.extS (w.S u)) (w.R u (o, m)) m
/-- The game's answers: the signature itself, beside the extra information of the abstract game. -/
noncomputable def realC (w : World t) (q : Qry t) : Ans t × Option (P × R × π.Body) :=
  (real π.absF mk w q, match q with
    | .sign u o m => π.signW mk w u o m
    | _ => none)
/-- The winning condition of the forgery game. -/
def Forge {α : Type} (w : World t) (θ : List (Qry t × α)) (x : U × M × P × R × π.Body) : Prop :=
  π.Vf (π.HW mk w) (π.H8W w) (π.vkW mk w x.1) x.2.1 x.2.2 ∧ ¬ asked θ (.corrupt x.1) ∧
    ∀ o, ¬ asked θ (.sign x.1 o x.2.1)
/-- The evaluations of the final Vf are among those made. -/
def Checked {α : Type} (w : World t) (θ : List (Qry t × α)) (x : U × M × P × R × π.Body) : Prop :=
  asked θ (.ev8 (x.2.2.1, x.2.2.2.1, π.vkW mk w x.1, x.2.1)) ∧
  ∀ e ∈ π.VfT (π.HW mk w) (π.H8W w) (π.vkW mk w x.1) x.2.1 x.2.2,
    asked θ (.evH (x.2.2.1, π.code e.1, mk e.2))

theorem tab_W (w : World t) (u : U) (T : π.AdF) :
    π.graph.tab (π.HW mk w (w.P u)) (π.extS (w.S u)) T.1 = tabW π.absF mk w u T :=
  π.tab_val (fun T x => w.H (w.P u, T, mk x)) (w.S u) T
theorem vk_W (w : World t) (u : U) : π.vkW mk w u = tabW π.absF mk w u π.absF.top :=
  π.tab_W mk w u ⟨_, π.ok_top⟩

theorem win_of_forge {α : Type} {w : World t} {θ : List (Qry t × α)} {x}
    (hF : π.Forge mk w θ x) (hC : π.Checked mk w θ x) : Win π.absF mk w θ := by
  obtain ⟨u, m, p, r, b⟩ := x
  obtain ⟨h1, h2, h3⟩ := hF
  obtain ⟨h4, h5⟩ := hC
  refine ⟨u, m, h2, h3, ?_⟩
  simp only [vk_W, Vf, VfT] at h1 h4 h5
  by_cases hp : p = w.P u
  · subst hp
    refine .inr ⟨r, h4, π.desc_val ?_ (π.descent (π.HW mk w (w.P u)) b.raw (tabW π.absF mk w u ∘ π.code) _ _ ?_)⟩
    rotate_left
    · rw [Function.comp, π.code_ok π.ok_top]; exact h1
    · rintro T x o ⟨a, b, c⟩; exact ⟨a, h5 _ b, c⟩
  · obtain ⟨x, a, _, c⟩ := π.vf_last _ _ _ _ h1
    have := h5 _ (List.mem_of_getLast? a)
    simp only [HW, π.code_ok π.ok_top] at this c
    exact .inl ⟨p, mk x, hp, this, c⟩

/-- The signature, computed from the answer of the abstract game. -/
noncomputable def asm : Ans t → Option (P × R × π.Body)
  | .sig p v r D => (π.signT (fun T => (v.1 (π.code T)).getD D) (π.extS fun s => (v.2 s).getD default) D).map
      fun b => (p, r, b)
  | _ => none
theorem signT_view (V : π.AdF → Out) (S : π.SecF → Val) (D : Out) :
    π.signT (fun T => ((π.absF.view V S (π.absF.sel D)).1 (π.code T)).getD D)
      (π.extS fun s => ((π.absF.view V S (π.absF.sel D)).2 s).getD default) D =
    π.signT (V ∘ π.code) (π.extS S) D := by
  apply signT_congr
  · intro T h1 h2
    simp only [Abs.view, Function.comp]
    rw [if_neg (by rw [π.code_ok h1]; exact h2)]; rfl
  · intro s h1 h2
    simp only [extS, dif_pos h1, Abs.view]
    rw [if_neg]; · rfl
    rintro ⟨a, b⟩; exact h2.elim (fun h => h a) b
theorem realC_eq (w : World t) (q : Qry t) :
    π.realC mk w q = (real π.absF mk w q, π.asm (real π.absF mk w q)) := by
  cases q <;> try rfl
  rename_i u o m
  simp only [realC, real, asm, signW, sign, signT_view]
  rw [show π.vkOf (π.HW mk w) (w.P u) (π.extS (w.S u)) = _ from π.vk_W mk w u]
  congr 2
  apply signT_congr
  · intro T h1 _; rw [Function.comp, π.code_ok h1]; exact π.tab_W mk w u ⟨T, h1⟩
  · intros; rfl

/-- Share of digests each of whose k leaves is matched, at its position, by a list entry with the same index. -/
noncomputable def share [Fintype Out] {Q : ℕ} (L : Fin Q → Out) : ℝ :=
  pr fun D => ∀ i < π.k, ∃ j, π.idx (L j) = π.idx D ∧ π.lf (L j) i = π.lf D i
omit [Inhabited Γ] [Inhabited Val] in
theorem cov_eq [Fintype Out] {Q : ℕ} (L : Fin Q → Out) : π.absF.cov L = π.share L := by
  unfold Abs.cov share; congr 1; funext D; apply propext; constructor
  · intro h i hi
    obtain ⟨j, i', _, e⟩ := h ⟨_, π.ok_sel ⟨i, hi, rfl⟩⟩ ⟨i, hi, rfl⟩
    injection e with a b c; subst b; exact ⟨j, a.symm, c.symm⟩
  · rintro h ⟨s, hs⟩ ⟨i, hi, rfl⟩
    obtain ⟨j, a, b⟩ := h i hi
    exact ⟨j, i, hi, by simp only [a, b]⟩

variable [Finite Γ] [Fintype U] [Fintype Seed] [Fintype K] [Fintype P] [Fintype O] [Fintype M]
  [Fintype R] [Fintype Msg] [Fintype Val] [Fintype Out] [Fintype Y] [Nonempty Seed] [Nonempty K]
  [Nonempty P] [Nonempty R] [Nonempty Out]
variable (U Seed K P O R) in
noncomputable def eps1 : ℝ := max (crd O / crd R) (max (crd U / crd Seed) (crd U / crd K))
open Classical in
variable (U) in
noncomputable def eps2 (Q : ℕ) : ℝ :=
  𝔼 L : U → Fin Q → Out, max (max (2 / crd Val) (max (1 / crd Y) (crd U / crd Out))) (⨆ u, π.share (L u))
variable (U Seed K P Out) in
noncomputable def phi : ℝ := crd U ^ 2 / 2 * (1 / crd Seed + 2 / crd K + 1 / crd P + 1 / crd Out)
/-- Messages of fitting length are encoded injectively; truncations are balanced. -/
structure Fit : Prop where
  mk_inj : ∀ T x y, π.ok T → x.length = (π.kids T).length → y.length = (π.kids T).length →
    mk x = mk y → x = y
  tr_bal : ∀ x, pr (fun o => π.tr o = x) ≤ 1 / crd Val
  dig_bal : ∀ y, pr (fun o => π.dig o = y) ≤ 1 / crd Y
omit [Inhabited Γ] [Inhabited Val] in
theorem hit_le (hf : π.Fit mk) (V T) : pr (π.hit V T) ≤ max (1 / crd Val) (1 / crd Y) := by
  rcases T with _ | _ | _ | ⟨l, α, γ⟩ | _ | _
  all_goals try exact ((pr_le fun o h => h.2).trans (hf.tr_bal _)).trans (le_max_left _ _)
  refine ((pr_le fun o h => ?_).trans (hf.dig_bal (π.dig (V (.dg l α ((π.gs V l α).getD γ)))))).trans
    (le_max_right _ _)
  obtain ⟨γ, a, b⟩ := h; rw [a]; exact b
end Par
end HashSigs
