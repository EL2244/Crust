import NoAdvice.Method.FastTime
import NoAdvice.Circuits.GarbledRows
import NoAdvice.Circuits.GarbledInstance
import NoAdvice.Circuits.Hardness

/-! # Garbling keeps the hint problem hard on average

To draw an instance of the new problem, draw an old one with its hidden bits, evaluate its circuit, and draw the active
keys and the inactive rows. A key comes with the coins Ω from which H draws its evaluation points, and `dec` evaluates
the weak function at these points. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Fast
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif
open Pke.Garble (UNet)
open Pke.WeakPrfs (openRows' garble' helpers)

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {R I Γ β Ω : α → Type} [∀ a, Coded (R a)] [∀ a, Fintype (R a)]
  [∀ a, Coded (I a)] [∀ a, Fintype (I a)] [∀ a, Coded (Γ a)] [∀ a, Fintype (Γ a)] [∀ a, Coded (β a)]
  [∀ a, Coded (Ω a)] [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)] {lam : α → ℕ}
  {N : ∀ a, Net (R a) (I a) (Γ a) (I a × Option (Fin (lam a)))}
  (dec : ∀ a, V (lam a) → β a → Labels (lam a)) (H : ∀ a, Ω a × V (lam a) → Row (Γ a) × F2 → β a)
  (hides : Secure e (fun a => law fun k => (H a k, fun q => dec a k.2 (H a k q)))
    fun a => law fun p : (Ω a × V (lam a)) × (Row (Γ a) × F2 → Labels (lam a)) => (H a p.1, p.2))
  (hN : UNet e N) (hΓ : Unif.Listed e Γ) (hlam : PTime e lam) (hΩ : Coins e Ω)
  (hdec : PTime (ext (ext e fun a => V (lam a)) fun k => β k.1) fun q => dec q.1.1 q.1.2 q.2)
  (hH : PTime (ext e fun a => Ω a × V (lam a)) fun k => H k.1 k.2)
include hides hN hΓ hlam hΩ hdec hH

section OneInstance
variable [∀ a, DecidableEq (Γ a)] {f : ∀ a, (R a → F2) → (I a → F2) → I a × Option (Fin (lam a)) → F2}
  {g : ∀ a, R a → F2} {x : ∀ a, I a → F2} {val : ∀ a, Γ a → F2} (computes : ∀ a, (N a).Computes (f a))
  (hg : PTime e g) (hx : PTime e x)
  (gate : ∀ a w, val a w =
    ((N a).table w (((N a).left w).elim (x a) (val a)) (((N a).right w).elim (x a) (val a))).elim id (g a))
include computes hg hx gate

/-- Fix the active keys, which are W and κ, the active labels y and the other labels U. Then the garbled circuit looks
like a list of rows of which only the active ones mean anything. -/
theorem secure_garbled_rows {W : ∀ a, I a ⊕ Γ a → Ω a} {κ : ∀ a, I a ⊕ Γ a → V (lam a)}
    {y : ∀ a, Γ a × Option (Fin (lam a)) → V (lam a)} {U : ∀ a, Γ a × Option (Fin (lam a)) → F2 → V (lam a)}
    (hW : PTime e W) (hκ : PTime e κ) (hy : PTime e y) (hU : PTime e U) :
    Secure e (fun a => law fun k => garble' (N a) (dec a) (H a)
        (plant₂ (y a) (hiddenBits (val a) fun w => κ a (.inr w)) (U a)) (g a)
        (plant₂ (fun u => (W a u, κ a u)) (Sum.elim (x a) (val a)) k))
      fun a => law fun p =>
        (publicRows (N a) (dec a) (H a) (Sum.elim (x a) (val a)) (fun u => (W a u, κ a u)) (y a) p,
          plant₂ (y a) (hiddenBits (val a) fun w => κ a (.inr w)) (U a)) := by
  have hI := hx.listed
  have hval := Garbling.ptime_values computes hN hΓ hg hx gate
  obtain ⟨L, hL, eq⟩ := exists_name (show PTime e fun a =>
    plant₂ (y a) (hiddenBits (val a) fun w => κ a (.inr w)) (U a) by unfold plant₂ hiddenBits; ptime)
  have active (a) (k : F2 → Ω a × V (lam a)) (w) (hk : k (val a w) = (W a (.inr w), κ a (.inr w))) :
      rowLabels (N a) (L a) (g a) (fun b => (k b).2) (activeRow (N a) (Sum.elim (x a) (val a)) w) =
        fun o => y a (w, o) := by
    funext o
    simp only [rowLabels, activeRow, ← gate a w, hk, eq]
    exact ite_eq_left rfl
  have rows := (secure_inactive_rows computes H (fun a k q => dec a k.2 (H a k q)) (fun a => Sum.elim (x a) (val a))
    (fun a u => (W a u, κ a u)) (fun a k => rowLabels (N a) (L a) (g a) fun b => (k b).2) (fun a w o => y a (w, o))
    hides active (by have := hN.table; unfold rowLabels; dsimp only; ptime) (by ptime) (by ptime)).map
    fun a r => (r, L a)
  subst eq
  exact rows

/-- The garbled circuit of one old instance looks like a random new instance together with its labels. -/
theorem secure_garbled_instance {labels : ∀ a, I a → V (lam a)} (hlabels : PTime e labels)
    (out : ∀ a q, Option.elim q.2 (x a q.1) (labels a q.1) = val a ((N a).out q)) :
    Secure e (fun a => law fun p : GarblerCoins (I a) (Γ a) (Ω a) (lam a) × (I a → F2 → V (lam a)) =>
        garble' (N a) (dec a) (H a) p.1.2.1 (g a)
          fun u b => (p.1.1 u b, Sum.elim (plant₂ (labels a) (x a) p.2) p.1.2.2 u b))
      fun a => law fun p : InstanceCoins (I a) (Γ a) (Ω a) (lam a) × _ =>
        let new := newInstance (N a) (dec a) (H a) (x a) (val a) (labels a) p.1
        (new.1, plant₂ (openRows' (N a) (dec a) new) new.2 p.2) := by
  have hI := hx.listed
  refine Secure.congr (e := e) ?_ (fun a => law_garble (N a) (dec a) (H a) (x a) (val a) (labels a) (g a))
    fun a => law_newInstance (dec a) (H a) (out a)
  refine Secure.law_prod ?_
  exact (secure_garbled_rows (e := ext e fun a => ActiveCoins (I a) (Γ a) (Ω a) (lam a))
    (W := fun p => p.2.1) (κ := fun p => Sum.elim (labels p.1) p.2.2.1) (y := fun p => p.2.2.2.2)
    (U := fun p => p.2.2.2.1) (fun p => dec p.1) (fun p => H p.1) hides.weaken (hN.pull _ ptree_ext)
    (hΓ.pull _ ptree_ext) hlam.weaken hΩ.weaken (by ptime) (by ptime) (fun p => computes p.1) hg.weaken hx.weaken
    (fun p => gate p.1) (by ptime) (by ptime) (by ptime) (by ptime) :)

end OneInstance

/-- **Garbling keeps a hint problem hard** (the first part of Proposition 17.3 of the paper). If the circuit N computes
the hidden bits and the labels of a problem that is hard on average, then so is the problem whose labels are the
decryptions of the active rows of N. -/
theorem HardOnAverage.garbled {φ : ∀ a, (R a → F2) × (I a → F2) → I a → V (lam a)} {i₀ : ∀ a, I a}
    (hard : HardOnAverage e φ i₀) (computes : ∀ a, (N a).Computes fun g x q => q.2.elim (x q.1) (φ a (g, x) q.1))
    (hI : Unif.Listed e I) (hi : PTime e i₀) (hφ : PTime (ext e fun a => (R a → F2) × (I a → F2)) fun s => φ s.1 s.2) :
    HardOnAverage e (fun a => openRows' (N a) (dec a)) fun a => place (N a) (.inl (i₀ a)) none := by
  classical
  choose val gate out using fun s : Σ a, (R a → F2) × (I a → F2) => (computes s.1).value s.2.1 s.2.2
  have hval : PTime (ext e fun a => (R a → F2) × (I a → F2)) val := Garbling.ptime_values (fun s => computes s.1)
    (hN.pull _ ptree_ext) (hΓ.pull _ ptree_ext) PTime.var.fst PTime.var.snd gate
  have near := secure_garbled_instance (e := ext e fun a => (R a → F2) × (I a → F2)) (fun s => dec s.1)
    (fun s => H s.1) hides.weaken (hN.pull _ ptree_ext) (hΓ.pull _ ptree_ext) hlam.weaken hΩ.weaken (by ptime)
    (by ptime) (fun s => computes s.1) PTime.var.fst PTime.var.snd gate hφ fun s => congrFun (out s)
  obtain ⟨left, right, table, -⟩ := hN
  obtain ⟨new, hnew, eq⟩ := exists_name (show
    PTime (ext (ext e fun a => (R a → F2) × (I a → F2)) fun s => InstanceCoins (I s.1) (Γ s.1) (Ω s.1) (lam s.1))
      fun ξ => newInstance (N ξ.1.1) (dec ξ.1.1) (H ξ.1.1) ξ.1.2.2 (val ξ.1) (φ ξ.1.1 ξ.1.2) ξ.2 by
    unfold newInstance publicRows hiddenBits helpers masked activeRow plant₂
    ptime)
  -- The reduction garbles N, with the labels that it is given as the keys of the inputs.
  obtain ⟨Ω', _, _, _, draw, coins, hdraw, unpredictable⟩ := hard.through
    (fun a (θ : GarblerCoins (I a) (Γ a) (Ω a) (lam a)) p =>
      garble' (N a) (dec a) (H a) θ.2.1 p.1 fun u b => (θ.1 u b, Sum.elim p.2 θ.2.2 u b))
    (fun a s (ξ : InstanceCoins (I a) (Γ a) (Ω a) (lam a)) (z : Γ a × Option (Fin (lam a)) → F2 → V (lam a)) =>
      ((new ⟨⟨a, s⟩, ξ⟩).1, plant₂ (openRows' (N a) (dec a) (new ⟨⟨a, s⟩, ξ⟩)) (new ⟨⟨a, s⟩, ξ⟩).2 z))
    hi (by ptime) (by unfold garble' helpers masked rowLabels; dsimp only; ptime) (by subst eq; exact near)
  have same (ξ) : (new ξ).2 (place (N ξ.1.1) (.inl (i₀ ξ.1.1)) none) = ξ.1.2.2 (i₀ ξ.1.1) :=
    eq ▸ hiddenBits_place (congrFun (out ξ.1)) ξ.2.2.1 (.inl (i₀ ξ.1.1)) none
  exact ⟨fun a => Ω' a × InstanceCoins (I a) (Γ a) (Ω a) (lam a), inferInstance, inferInstance, inferInstance,
    fun a ω => new ⟨⟨a, draw a ω.1⟩, ω.2⟩, by ptime, by ptime, by simpa only [same] using unpredictable⟩

end NoAdvice
