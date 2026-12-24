import MaskedHiding.TraceDefs
import Reproof.FreezingAndKeyedLeaf
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

section sweep
variable {Ω A B : Type} [Finite Ω] [AddCommGroup Ω] [Finite B] [Nonempty B]

theorem given_of_law {G : Type} (ν : Law G) (ι : G → Ω) (φ : Ω → A) (ψ : Ω → B)
    (ha : ∀ x σ, φ (x + ι σ) = φ x) (hb : ∀ x, ν.map (fun σ => ψ (x + ι σ)) = unif B) :
    UnifGiven (unif Ω) φ ψ := by
  refine ext_E fun f => ?_
  simp only [E_map, E_bind]
  calc _ = ν.E fun σ => (unif Ω).E fun x => f (φ (x + ι σ), ψ (x + ι σ)) := by
        rw [← ν.E_const ((unif Ω).E _)]
        exact ν.E_congr fun σ => (E_unif_add' (ι σ) fun x => f (φ x, ψ x)).symm
    _ = _ := by
        rw [E_comm]
        refine E_congr _ fun x => ?_
        rw [← hb x]; simp only [E_map, ha]

theorem given_of_shift [AddCommGroup B] (φ : Ω → A) (ψ : Ω → B)
    (h : ∀ τ, ∃ σ, ∀ x, φ (x + σ) = φ x ∧ ψ (x + σ) = ψ x + τ) : UnifGiven (unif Ω) φ ψ := by
  choose ι h using h
  refine given_of_law (unif B) ι φ ψ (fun x σ => (h σ x).1) fun x => ext_E fun f => ?_
  simp only [E_map, (h _ x).2, E_unif_add]

omit [Finite Ω] [AddCommGroup Ω] in
theorem UnifGiven.unif [Finite A] [Nonempty A] {μ : Law Ω} {φ : Ω → A} {ψ : Ω → B}
    (h : UnifGiven μ φ ψ) (h0 : μ.map φ = Law.unif A) :
    μ.map (fun x => (φ x, ψ x)) = Law.unif (A × B) := by
  rw [h, h0]; exact ext_E fun f => by simp [E_unif_prod]

omit [Finite Ω] [AddCommGroup Ω] in
theorem UnifGiven.E {μ : Law Ω} {φ : Ω → A} {ψ : Ω → B} (h : UnifGiven μ φ ψ) (f : A → B → ℝ) :
    (μ.E fun x => f (φ x) (ψ x)) = μ.E fun x => (Law.unif B).E (f (φ x)) := by
  have := congrArg (fun l => Law.E l fun p => f p.1 p.2) h
  simpa using this

omit [Finite Ω] [AddCommGroup Ω] in
theorem UnifGiven.comp {A' : Type} {μ : Law Ω} {φ : Ω → A} {ψ : Ω → B} (h : UnifGiven μ φ ψ)
    (g : A → A') : UnifGiven μ (fun x => g (φ x)) ψ :=
  ext_E fun f => by simpa using h.E fun a b => f (g a, b)

theorem unif_of_shift [AddCommGroup B] (ψ : Ω → B)
    (h : ∀ τ, ∃ σ, ∀ x, ψ (x + σ) = ψ x + τ) : (unif Ω).map ψ = unif B := by
  have := given_of_shift (fun _ => ()) ψ (by simpa using h)
  exact ext_E fun f => by simpa using this.E fun _ b => f b

theorem onto_unif {G B : Type} [Finite G] [AddCommGroup G] [Finite B] [AddCommGroup B] (L : G →+ B)
    (hL : Function.Surjective L) (b : B) : (unif G).map (fun σ => b + L σ) = unif B :=
  unif_of_shift _ fun τ => by
    obtain ⟨σ, rfl⟩ := hL τ
    exact ⟨σ, fun x => by rw [map_add, add_assoc]⟩

theorem sweep {s : ℕ} {V : Fin s → Type} [∀ i, Finite (V i)] [∀ i, Nonempty (V i)]
    (φ : ∀ i, Ω → V i) (S : Fin s → Set Ω) [∀ i, Nonempty (S i)]
    (ha : ∀ x i j, j < i → ∀ σ ∈ S i, φ j (x + σ) = φ j x)
    (hb : ∀ x i, (unif (S i)).map (fun σ => φ i (x + σ)) = unif (V i)) :
    (unif Ω).map (fun x i => φ i x) = unif (∀ i, V i) := by
  rw [← pi_unif]
  ext v
  have key : ∀ n, n ≤ s → ((unif Ω).E fun x =>
      ∏ i ∈ univ.filter (fun i : Fin s => i.val < n), if φ i x = v i then (1:ℝ) else 0)
      = ∏ i ∈ univ.filter (fun i : Fin s => i.val < n), (Nat.card (V i) : ℝ)⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have e : univ.filter (fun i : Fin s => i.val < n + 1)
          = insert ⟨n, hn⟩ (univ.filter fun i : Fin s => i.val < n) := by
        ext i; simp [Fin.ext_iff]; omega
      have g := given_of_law (unif (S ⟨n, hn⟩)) (fun σ => σ.1)
        (fun x => ∏ i ∈ univ.filter (fun i : Fin s => i.val < n), if φ i x = v i then (1:ℝ) else 0)
        (φ ⟨n, hn⟩) (fun x σ => prod_congr rfl fun i hi => by
          rw [ha x ⟨n, hn⟩ i (by simpa [Fin.lt_def] using hi) _ σ.2]) (fun x => hb x _)
      have := g.E fun a b => (if b = v ⟨n, hn⟩ then (1:ℝ) else 0) * a
      simp only [e]
      rw [prod_insert (by simp), ← ih (by omega)]
      simp only [prod_insert (show (⟨n, hn⟩ : Fin s) ∉ univ.filter fun i : Fin s => i.val < n by simp)]
      rw [this, ← E_mul]
      refine E_congr _ fun x => ?_
      rw [E_mul', ← w_eq, w_unif]
  have := key s le_rfl
  simp only [Fin.is_lt, filter_true] at this
  rw [w_map]
  show _ = ∏ i, (unif (V i)).w (v i)
  simp only [w_unif]
  rw [← this]
  refine E_congr _ fun x => ?_
  rw [prod_ite_zero]; simp [funext_iff]
end sweep

section traces
variable {Msg C Ω Ω' : Type} (Ps : List C → Prop) (Γ : List Msg → C)

def Cons : ℕ → View Msg C → Prop
  | 0, v => v = ([], [])
  | n + 1, v => (¬ Ps v.2 ∧ Cons n v) ∨
      ∃ m ms cs, v = (m :: ms, Γ (m :: ms) :: cs) ∧ Ps cs ∧ Cons n (ms, cs)

theorem trace_iff (P : List C → Msg) (n : ℕ) (v : View Msg C) :
    trace Ps P Γ n = v ↔ Cons Ps Γ n v ∧ fed P v.2 = v.1 := by
  induction n generalizing v with
  | zero =>
    simp only [trace, Cons]
    exact ⟨fun h => by subst h; simp [fed], fun h => h.1.symm⟩
  | succ n ih =>
    simp only [trace, Cons]
    have h0 := (ih _).mp rfl
    constructor
    · rintro rfl
      split_ifs with h
      · exact ⟨Or.inr ⟨_, _, _, rfl, h, h0.1⟩, by simp [fed, h0.2]⟩
      · exact ⟨Or.inl ⟨h, h0.1⟩, h0.2⟩
    · rintro ⟨⟨h, hc⟩ | ⟨m, ms, cs, rfl, h, hc⟩, hf⟩
      · rw [(ih v).mpr ⟨hc, hf⟩, if_neg h]
      · simp only [fed, List.cons.injEq] at hf
        rw [(ih (ms, cs)).mpr ⟨hc, hf.2⟩, if_pos h]; simp [hf.1]

theorem cons_shape (n : ℕ) (v : View Msg C) (h : Cons Ps Γ n v) :
    v.2.length ≤ n ∧ (v.2 = [] ∨ ∃ c cs, v.2 = c :: cs ∧ Ps cs) := by
  induction n generalizing v with
  | zero => cases h; simp
  | succ n ih =>
    rcases h with ⟨-, h⟩ | ⟨m, ms, cs, rfl, h, hc⟩
    · exact ⟨(ih v h).1.trans (by omega), (ih v h).2⟩
    · exact ⟨by simpa using (ih _ hc).1, Or.inr ⟨_, _, rfl, h⟩⟩

theorem trace_law (μ : Law Ω) (μ' : Law Ω') (P : Ω → List C → Msg) (P' : Ω' → List C → Msg) (n : ℕ)
    (h : ∀ c, Ps c → c.length < n →
      μ.map (fun x => msgs (P x) c) = μ'.map fun x => msgs (P' x) c) :
    μ.map (fun x => trace Ps (P x) Γ n) = μ'.map fun x => trace Ps (P' x) Γ n := by
  ext v
  simp only [w_map, trace_iff]
  by_cases hc : Cons Ps Γ n v
  · simp only [hc, true_and]
    obtain ⟨hl, e | ⟨c, cs, e, hp⟩⟩ := cons_shape Ps Γ n v hc
    · simp [e, fed, Pr]
    · have := congrArg (fun l => l.w v.1) (h cs hp (by rw [e] at hl; simpa using hl))
      simpa only [w_map, e, msgs, fed] using this
  · simp [hc, Pr]

theorem msgs_drop (P : List C → Msg) (e c : List C) : (msgs P (e ++ c)).drop e.length = msgs P c := by
  induction e with
  | nil => rfl
  | cons a e ih => simpa [msgs, fed] using ih

theorem prefix_law (μ : Law Ω) (μ' : Law Ω') (P : Ω → List C → Msg) (P' : Ω' → List C → Msg)
    (e c : List C) (h : μ.map (fun x => msgs (P x) (e ++ c)) = μ'.map fun x => msgs (P' x) (e ++ c)) :
    μ.map (fun x => msgs (P x) c) = μ'.map fun x => msgs (P' x) c := by
  refine ext_E fun f => ?_
  have := congrArg (fun l => Law.E l fun m => f (m.drop e.length)) h
  simpa only [E_map, msgs_drop] using this
end traces
end MaskedHiding
