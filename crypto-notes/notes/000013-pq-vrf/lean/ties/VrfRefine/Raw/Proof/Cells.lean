import VrfRefine.Raw.Proof.Core
import Vrf.Qrom.Hide
import Vrf.Core.Proof.Lifts
/-! # Cells are exact, and what an answer costs -/
noncomputable section
namespace VrfRefine.Raw.Proof
open Classical Common Function Vrf.Core Vrf.Core.Proof Vrf.Math Vrf.Qrom
variable {S Q Z ι α γ : Type} {B : S → Type} {R : Q → Type} {V : Z → Type} {K : Cells B R} {β : (s : S) → PMF (B s)}
  {ν : (x : Q) → PMF (R x)} [∀ s, Inhabited (B s)] {k : ℕ}

theorem homed (h : K.Sound β ν k) (p : Mixed (S := S) (B := B) (R := R) α) (c : Law.Calls (onSide fun x => (K.home x).isNone) p 0) :
    (Env.random β).law ((K.bridge β).real p) = (Env.random ν).law ((K.bridge β).ideal p) := by
  rw [← core h, ← law_left _ (.random ν), law_random_two]
  refine law_of_fixed (tabled_random _) fun g => ?_
  induction p with
  | ret a => rfl
  | draw d f ih => exact bind_congr_support d fun b m => ih b (c b m)
  | ask y f ih =>
    have c' (r) : Law.Calls (onSide fun x => (K.home x).isNone) (f r) 0 := by simpa using c.2 r
    show fixed g (left (_ >>= _)) = fixed g (_ >>= _)
    rw [left, via_bind, Hop.fixed_bind, Hop.fixed_bind]
    refine congrArg₂ PMF.bind ?_ (funext fun r => ih r (c' r))
    rcases y with s | x
    · rfl
    · have : K.home x ≠ none := by have := c.1; simpa [Option.isSome_iff_ne_none] using this
      exact congrArg (fixed g) (if_neg this).symm
theorem reads_bind {a o : Z → Bool} {p : Prog Z V α} {f : α → Prog Z V γ} {m n : ℕ} (hp : Vrf.Qrom.Reads a o p m)
    (hf : ∀ x j, n ≤ j → Vrf.Qrom.Reads a o (f x) j) (j : ℕ) (l : m + n ≤ j) : Vrf.Qrom.Reads a o (p >>= f) j := by
  induction p generalizing m j with
  | ret x => exact hf x j (by omega)
  | draw => exact hp.elim
  | ask z g ih => exact ⟨hp.1, by have := hp.2.1; omega, fun r => ih r (hp.2.2 r) _ (by have := hp.2.1; omega)⟩
theorem reads_look (l : List Q) (W : Z → Type) : Vrf.Qrom.Reads all Sum.isLeft
    (l.mapM fun x => Sigma.mk x <$> call (R := Two R W) (.inl x)) l.length := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [List.mapM_cons]
    exact ⟨rfl, by simp, fun _ => reads_bind (n := 0) ih (fun _ _ _ => by trivial) _ (by simp)⟩
theorem plain_bind {p : Prog Z V α} {f : α → Prog Z V γ} {m n : ℕ} (hp : Law.Plain (fun _ => true) p m)
    (hf : ∀ x j, n ≤ j → Law.Plain (fun _ => true) (f x) j) (j : ℕ) (l : m + n ≤ j) : Law.Plain (fun _ => true) (p >>= f) j := by
  induction p generalizing m j with
  | ret x => exact hf x j (by omega)
  | draw => exact hp.elim
  | ask z g ih => exact ⟨rfl, by have := hp.2.1; omega, fun r => ih r (hp.2.2 r) _ (by have := hp.2.1; omega)⟩
theorem plain_look (l : List ι) (e : ι → Z) (f : (i : ι) → V (e i) → γ) : Law.Plain (fun _ => true)
    (l.mapM fun x => f x <$> call (e x)) l.length := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [List.mapM_cons]
    exact ⟨rfl, by simp, fun _ => plain_bind (n := 0) ih (fun _ _ _ => by trivial) _ (by simp)⟩
theorem calls_look (m : Q → Bool) (l : List Q) (W : Z → Type) (w : ℕ) (hw : ∀ x ∈ l, (m x).toNat ≤ w) : Law.Calls (onBelow m)
    (l.mapM fun x => Sigma.mk x <$> call (R := Two R W) (.inl x)) (l.length * w) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [List.mapM_cons]
    exact Hop.calls_le (calls_map_call _ _ (hw x (by simp)))
      (fun _ => Hop.calls_add (m := 0) (ih fun y hy => hw y (by simp [hy])) fun _ => trivial) (by simp [Nat.succ_mul, add_comm])
theorem reads : CellsExact := fun S Q B R _ K β ν k h => by
  refine ⟨fun _ => homed h, fun all α p => homed h p ?_, fun s t => ⟨typedHost K (.inl s), ?_, ?_, rfl⟩, noDraw_read, fun r hr x => ?_, fun m' m hm s t => ?_⟩
  · induction p with
    | ret => trivial
    | draw _ _ ih => exact fun b _ => ih b
    | ask y f ih => exact ⟨by rcases y with s | x <;> simp [Option.isSome_iff_ne_none, all], fun r => by simpa using ih r⟩
  · dsimp only [typedHost]; split
    · exact reads_bind (n := 0) (reads_look ..) (fun _ _ _ => by exact ⟨rfl, Nat.zero_le _, fun _ => trivial⟩) _ (h.once _).2.2
    · exact ⟨rfl, Nat.zero_le _, fun _ => trivial⟩
  · dsimp only [typedHost]; split
    · exact plain_bind (n := 1) (plain_look _ Sum.inl _) (fun _ _ l => by exact ⟨rfl, l, fun _ => trivial⟩) _ (Nat.succ_le_succ (h.once _).2.2)
    · exact ⟨rfl, by simp, fun _ => trivial⟩
  · refine plain_bind (n := 0) (plain_look _ id _) (fun _ _ _ => by trivial) _ ?_
    cases K.home x
    exacts [Nat.zero_le _, hr _]
  · refine Hop.calls_add (m := 0) (p := typedHost K (.inl s)) ?_ fun _ => trivial
    dsimp only [typedHost]; split
    · rename_i e
      refine Hop.calls_le (m := 0) (calls_look m _ _ (m' s).toNat fun x hx => ?_) (fun _ => calls_map_call _ _ le_rfl) ?_
      · cases c : m x
        · simp
        · simp [hm _ s e.choose_spec x hx c]
      · have := (h.once e.choose).2.2
        cases m' s
        · simp
        · exact (Nat.mul_one _).trans_le this
    · exact Hop.calls_call _ (Nat.zero_le _)
theorem near : CloseLaws := fun S Q B R _ K β ν k h ν' o ε h0 same close p j q d n cnt u e => by
  obtain rfl : u = (Env.random ν).Pr ((K.bridge β).ideal p) := e.elim id fun e => by rw [e.2, Env.Pr, homed h p e.1]; rfl
  exact (closeSamples Q R ν ν' _ o j q d n ε h0 cnt same).2 close
theorem singles : Singles := by
  refine fun S Q B R _ used string cut β ν inj law => ⟨⟨fun c => by simp [single], fun c c' s a b => ?_, fun x c => ?_, fun c => ?_⟩,
    fun G rest x => ?_⟩
  · exact Subtype.ext (inj _ _ c.2 c'.2 ((List.mem_singleton.1 a).symm.trans (List.mem_singleton.1 b)))
  · simp only [single, List.mem_singleton]
    split
    · exact ⟨fun e => congrArg Subtype.val (Option.some.inj e), fun e => congrArg some (Subtype.ext e)⟩
    · exact ⟨nofun, fun e => absurd (e ▸ c.2) ‹_›⟩
  · refine ext_mean fun φ => ?_
    simp only [drawn, Cells.cuts, single, List.mapM_cons, List.mapM_nil, mean_map, mean_bind', mean_pure', ← law c.1 c.2,
      List.map_cons, List.map_nil, pick, dif_pos]
  · simp only [Cells.table, single]; split
    · simp [pick]
    · rfl
theorem unif_comp {A I J : Type} [Fintype A] [Nonempty A] [Fintype I] [Fintype J] {e : I → J} (he : e.Injective) :
    (unif (J → A)).map (· ∘ e) = unif (I → A) := by
  · refine ext_mean fun φ => ?_
    let r := Equiv.piEquivPiSubtypeProd (· ∈ Set.range e) fun _ => A
    let u := (Equiv.ofInjective e he).arrowCongr (.refl A)
    rw [mean_map, ← mean_unif_congr r.symm, mean_unif_prod, ← mean_unif_congr u]
    refine mean_congr _ fun f _ => (mean_congr _ fun g _ => congrArg φ (funext fun i => ?_)).trans (mean_const _ _)
    simp [r, u, Equiv.piEquivPiSubtypeProd, Equiv.arrowCongr]
end VrfRefine.Raw.Proof
