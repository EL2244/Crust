import Reproof.SubtreeLeak
import Reproof.Indicators
/-! The leakage lower bounds tied to the compiler: what the model shows is a function of hashes and records. -/
open Finset Classical
noncomputable section
namespace Reproofs
open Law
attribute [local irreducible] Law.E Law.bind Law.map Law.pi Law.unif Law.ret

theorem SD_map {α β : Type} (p q : Law α) (g : α → β) : SD (p.map g) (q.map g) ≤ SD p q := by
  refine SD_le fun ψ h0 h1 => ?_
  rw [E_map, E_map]
  linarith [(abs_le.mp (le_SD p q (fun a => ψ (g a)) (fun _ => h0 _) fun _ => h1 _)).1]

variable {X W Ω Msg C J A V Z P : Type} [AddCommGroup A] [AddCommGroup V]
  (I : IOP X W Ω Msg C J A) (K : Compiler X Msg C J A V Z P) (c₀ : ℕ → C)

def kl (k : ℕ → A) : ℕ → List A
  | 0 => []
  | i + 1 => k i :: kl k i
theorem cs_len : ∀ i, (cs c₀ i).length = i
  | 0 => rfl
  | i + 1 => by simp [cs, cs_len i]
theorem fed_len (Q : List C → Msg) : ∀ c, (fed Q c).length = c.length
  | [] => rfl
  | _ :: c => by simp [fed, fed_len Q c]
theorem pre_cs {i} : ∀ n, i ≤ n → pre (cs c₀ n) i = cs c₀ i := by
  intro n h
  induction n, h using Nat.le_induction with
  | base => simp [pre, cs_len]
  | succ n h ih => rw [cs, pre_cons _ _ _ (by rwa [cs_len]), ih]
omit [AddCommGroup A] in
theorem kl_get (k : ℕ → A) : ∀ n, (kl k n).reverse = (List.range n).map k
  | 0 => rfl
  | n + 1 => by simp [kl, kl_get k n, List.range_succ]

theorem exec_const (hH : ∀ x T k m d so, K.H x T k m d so = c₀ m.length) (x w T r k s) : ∀ i,
    exec I K x w T r k s i = ⟨kl k i, fed (I.msg x w r) (cs c₀ i), cs c₀ i, fun j =>
      if I.rnd j < i then some (K.h x j (I.leaf x w r (cs c₀ (I.rnd j)) j + k (I.rnd j) + T (s j), s j),
        s j) else none⟩
  | 0 => rfl
  | i + 1 => by
    simp only [exec, exec_const hH x w T r k s i, hH, List.length_cons, fed_len, cs_len, kl, cs, fed,
      St.mk.injEq, true_and]
    funext j
    by_cases e : I.rnd j = i
    · simp [e]
    · have : I.rnd j < i + 1 ↔ I.rnd j < i := by omega
      simp only [e, ite_false, this]

theorem shown_leak_compiled_link {ι J' : Type} [Fintype ι] [Finite J'] [Finite X] [Finite J] [Finite A] [Finite V]
    [Finite Z] [Nonempty Z] (hH : ∀ x T k m d so, K.H x T k m d so = c₀ m.length)
    (hG : ∀ x v, K.Good x v) (x : ι → X) (hx : Function.Injective x) (w : ι → Bool → W)
    (p : ι → J' → J) (hp : ∀ q, Function.Injective (p q)) (hr : ∀ j, I.rnd j < I.n)
    (f : ι → Bool → View Msg C → J' → A) (hne : ∀ q v j, f q false v j ≠ f q true v j)
    (hf : ∀ q b r j, (I.coins (x q) (w q b)).w r ≠ 0 →
      I.leaf (x q) (w q b) r (cs c₀ (I.rnd (p q j))) (p q j)
        = f q b (fed (I.msg (x q) (w q b) r) (cs c₀ I.n), cs c₀ I.n) j) (σ : Law (J → V)) :
    ∃ (O : Type) (S : ShownLeak.Shown O (ι × J') A V) (μ : Bool → Law (O × (ι × J' → V))),
      SD (S.world Z (μ false) false) (S.world Z (μ true) true) ≤
      SD (shownAll I K σ x w false) (shownAll I K σ x w true) := by
  let dr : Bool → ι → Law ((V →+ A) × Ω × (ℕ → A) × (J → V)) := fun b q => K.key.bind fun T =>
    (I.coins (x q) (w q b)).bind fun r => (pi fun _ : Fin I.n => K.shift).bind fun k =>
      σ.map fun s => (T, r, (fun i => if h : i < I.n then k ⟨i, h⟩ else 0), s)
  obtain ⟨z⟩ : Nonempty Z := inferInstance
  let S : ShownLeak.Shown (ι → (V →+ A) × List A × View Msg C) (ι × J') A V := ⟨fun o j => (o j.1).1,
    fun o b j => f j.1 b (o j.1).2.2 j.2 + (o j.1).2.1.reverse.getD (I.rnd (p j.1 j.2)) 0,
    fun o j e => hne _ _ _ (add_right_cancel e)⟩
  let μ : Bool → Law ((ι → (V →+ A) × List A × View Msg C) × (ι × J' → V)) := fun b =>
    (pi (dr b)).map fun d => (fun q => ((d q).1, kl (d q).2.2.1 I.n,
      fed (I.msg (x q) (w q b) (d q).2.1) (cs c₀ I.n), cs c₀ I.n), fun j => (d j.1).2.2.2 (p j.1 j.2))
  suffices main : ∀ b, S.world Z (μ b) b = (shownAll I K σ x w b).map fun y =>
      ((fun j : ι × J' => y.1 (x j.1) (p j.1 j.2)),
      (fun q => ((y.2 q).1, (y.2 q).2.1, ((y.2 q).2.2.2.map Prod.fst).getD ([], []))),
      fun j : ι × J' => ((y.2 j.1).2.2.1 (p j.1 j.2)).getD z) from
    ⟨_, S, μ, by rw [main, main]; exact SD_map _ _ _⟩
  intro b
  have at' : ∀ b h q, (K.key.bind fun T => attemptS I {K with h := h} σ T (x q) (w q b))
      = (dr b q).map fun d => record I {K with h := h} (x q) d.1
        (exec I {K with h := h} (x q) (w q b) d.1 d.2.1 d.2.2.1 d.2.2.2 I.n) := fun b h q =>
    ext_E fun g => by simp only [attemptS, dr, bind_eq, pure_eq, E_bind, E_map, E_ret]
  have rs : ∀ g : (ι × J' → A × V → Z) → ℝ, (unif _).E g
      = (unif (X → J → A × V → Z)).E fun h => g fun j => h (x j.1) (p j.1 j.2) := by
    intro g
    let e : ι × J' ↪ X × J := ⟨fun j => (x j.1, p j.1 j.2), by
      rintro ⟨a, b⟩ ⟨a', b'⟩ e
      obtain rfl : a = a' := hx (Prod.mk.inj e).1
      exact congrArg _ (hp _ (Prod.mk.inj e).2)⟩
    rw [← E_unif_equiv (Equiv.curry X J _),
      ← E_unif_equiv (Equiv.piEquivPiSubtypeProd (· ∈ Set.range e) fun _ => A × V → Z).symm,
      E_unif_prod, ← E_unif_equiv ((Equiv.ofInjective e e.2).symm.arrowCongr (Equiv.refl _)) g]
    refine E_congr _ fun a => ((E_congr _ fun b => congrArg g (funext fun j => ?_)).trans (E_const _ _)).symm
    exact dite_eq_left ⟨j, rfl⟩
  refine ext_E fun g => ?_
  simp only [S, μ, ShownLeak.Shown.world, shownAll, at', pi_map, E_bind, E_map]
  rw [rs]
  refine E_congr _ fun h => E_congr' _ fun d hd => congrArg g ?_
  have sup : ∀ q, (I.coins (x q) (w q b)).w (d q).2.1 ≠ 0 := fun q => by
    rw [w_pi] at hd
    have : (dr b q).w (d q) ≠ 0 := prod_ne_zero_iff.mp hd q (mem_univ q)
    obtain ⟨T, -, e⟩ := supp_bind this
    obtain ⟨r, hr, e⟩ := supp_bind e
    obtain ⟨k, -, e⟩ := supp_bind e
    obtain ⟨s, -, e⟩ := supp_map e
    rw [← e]; exact hr
  simp only [record, exec_const I {K with h := h} c₀ hH, hG, ite_true, digests, hr, Option.map_some,
    Option.getD_some, kl_get, hf _ _ _ _ (sup _)]
  simp [hr]
end Reproofs
