import Vrf.Vole.AesHide.Proof.World
import Vrf.Vole.AesHide.Proof.Counts
import Vrf.Vole.Proof.CipherBoth
/-! # Tables whose third hash returns its digest

On such tables the proof at degree 2 runs as it does with no third hash. -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Fintype Finset Function
open scoped ENNReal
variable {P : Params}

def third : Z P → Bool | .inl (.third ..) => true | _ => false
def pinT (g : (z : Z P) → V P z) : (z : Z P) → V P z | .inl (.third h ..) => h | z => g z
def pin (ω : Ω P) : Ω P := (fun z => pinT (tab ω) (.inl z), ω.2)
theorem pinT_of {g : (z : Z P) → V P z} {z} (h : third z = false) : pinT g z = g z := by
  rcases z with z | z
  · cases z <;> first | rfl | cases h
  · rfl
theorem tab_pin (ω : Ω P) : tab (pin ω) = pinT (tab ω) := funext fun z => by rcases z with z | z | z <;> rfl
/-- The calls of the third hash returned their digests. -/
def Plainly (D : Log (V P)) : Prop := ∀ e ∈ D, third e.1 → ∀ g, pinT g e.1 = e.2
theorem agrees_pin (g) (D : Log (V P)) : Agrees (pinT g) D ↔ Plainly D ∧ Agrees g (D.filter fun e => !third e.1) := by
  refine ⟨fun h => ⟨fun e he t g' => Eq.trans ?_ (h e he), fun e he => ?_⟩, fun h e he => ?_⟩
  · obtain ⟨z | z, v⟩ := e
    · cases z <;> first | rfl | cases t
    · cases t
  · obtain ⟨a, b⟩ := List.mem_filter.1 he
    exact (pinT_of (by simpa using b)).symm.trans (h e a)
  · cases t : third e.1
    · exact (pinT_of t).trans (h.2 e (List.mem_filter.2 ⟨he, by simp [t]⟩))
    · exact h.1 e he t g
/-- With b the third hash returns its digest, and has no weights before it. -/
def Pinned (b : Bool) (ω : Ω P) : Prop := b = true → P.nh = 0 ∧ ∀ h a a0, ω.1 (.third h a a0) = h
def HitB (b : Bool) (e : Σ z, V P z) (D : Log (V P)) : Prop := (b = true → third e.1 = false) ∧ Hit e D
theorem hidden_plain : ∀ (ms : List (Made P)), ∀ l ∈ (hiddenAll ms).support, ∀ a ∈ l, ∀ ω, a.Holds (pin ω) ↔ a.Holds ω
  | [], l, h => by obtain rfl := (PMF.mem_support_pure_iff ..).1 h; nofun
  | m :: ms, l, h => by
    obtain ⟨x, hx, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
    intro a ha ω
    rcases List.mem_append.1 ha with ha | ha
    · simp only [Made.cells, List.mem_cons, List.mem_append, List.mem_map, List.cons_append] at ha
      rcases ha with rfl | rfl | (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩ <;> rfl
    · exact hidden_plain ms y hy a ha ω

variable [Fintype (Pt P)] {b : Bool} {D : Log (V P)}
variable (P) in
def μB : Bool → PMF (Ω P) | true => (μ P).map pin | false => μ P
theorem pinned_μB (fl : Flat P b) : ∀ ω ∈ (μB P b).support, Pinned b ω := by
  rintro ω h rfl
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact ⟨(fl rfl).2, fun _ _ _ => rfl⟩
theorem upon_pin (f : Ω P → ℝ≥0∞) : upon (μB P true) tab D f =
    ind (Plainly D) * upon (μ P) tab (D.filter fun e => !third e.1) fun ω => f (pin ω) := by
  rw [upon, upon, μB, mean_map, ← mean_mul]
  exact mean_congr _ fun ω _ => by rw [tab_pin, agrees_pin, ind_and, mul_assoc]
theorem plantB {ms l} (hl : l ∈ (hiddenAll ms).support) (h : Apart D l) :
    upon (μB P b) tab D (fun _ => 1) ≤ upon (μB P b) tab D (weight l) := by
  cases b
  · exact plant h
  rw [upon_pin, upon_pin]
  refine mul_le_mul_right ((plant ⟨h.1, fun a ha e he => h.2 a ha e (List.mem_of_mem_filter he)⟩).trans_eq
    (upon_congr fun ω _ => ?_)) _
  rw [weight, weight, ind_congr (forall₂_congr fun a ha => hidden_plain ms l hl a ha ω)]
theorem key_leB {σ : Dg} (h : ∀ e ∈ D, ∀ x, e.1 ≠ .inr (.inr (σ, x))) (x k : Blk) :
    upon (μB P b) tab D (fun ω => ind (ω.2.2 σ x = k)) ≤ (2 ^ 128)⁻¹ * upon (μB P b) tab D fun _ => 1 := by
  cases b
  · exact key_le h x k
  rw [upon_pin, upon_pin, mul_left_comm]
  exact mul_le_mul_right (key_le (fun e he => h e (List.mem_of_mem_filter he)) x k) _
theorem hit_leB {N : ℕ} (z : Z P) (D : Log (V P)) (hN : D.length ≤ N) :
    upon (μB P b) tab D (fun ω => ind (HitB b ⟨z, tab ω z⟩ D)) ≤ 2 * N / 2 ^ 256 * upon (μB P b) tab D fun _ => 1 := by
  cases b
  · exact (upon_mono fun _ _ => ind_mono And.right).trans (hit_le z D hN)
  cases t : third z
  swap
  · exact (upon_mono (f' := fun _ => 0) fun ω _ => (ind_neg fun h => by simpa [t] using h.1 rfl).le).trans (by simp [upon])
  rw [upon_pin, upon_pin, mul_left_comm]
  refine mul_le_mul_right (le_trans (upon_mono fun ω _ => ind_mono fun h => ?_)
    (hit_names z _ D hN fun e he => List.mem_of_mem_filter he)) _
  rw [tab_pin, pinT_of t] at h
  exact h.2
end Vrf.Vole.Cipher
