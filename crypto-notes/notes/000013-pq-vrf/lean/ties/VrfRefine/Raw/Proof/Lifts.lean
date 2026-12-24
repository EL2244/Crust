import VrfRefine.Raw.Proof.Run
import Vrf.Qrom.Played
import Vrf.Math.Absorb
/-! # Further oracles, fixed tables, counts and the lift -/
noncomputable section
namespace VrfRefine.Raw.Proof
open Classical Vrf.Core Vrf.Core.Proof Vrf.Qrom
open Common hiding right
open Quantum (Code Attacker Same)
open Vrf.Absorb (absorb)
variable {S Q C Z I α β σ : Type} {B : S → Type} {R : Q → Type} {RC : C → Type} {V : Z → Type} (b : Bridge B R)

/-- A routine of the bridge beside further calls. -/
def wide (RC : C → Type) : (x : Q ⊕ Z) → Prog ((Q ⊕ C) ⊕ Z) (Two (Two R RC) V) (Two R V x)
  | .inl x => call (R := Two (Two R RC) V) (.inl (.inl x)) | .inr z => call (R := Two (Two R RC) V) (.inr z)
theorem backs_inl (s t) : backs b RC (.inl s) t = (b.back s t).via (wide RC) :=
  congrArg (Prog.via · (b.back s t)) (funext fun x => by cases x <;> rfl)
theorem backs_inr (c t) : backs b RC (.inr c) t = (·, t) <$> call (R := Two (Two R RC) b.V) (.inl (.inr c)) := rfl

/-! ## Further oracles -/
theorem law_absorb (E : Env Q R) (O : Env C RC) (p : Prog _ (Two R RC) α) : (Vrf.Core.beside E O).law p = E.law (absorb O p) :=
  (law_inline E O p).symm.trans (congrArg (fun h => E.law (sample O.start >>= fun t => Prod.fst <$> p.serve h t))
    (funext fun x => by cases x <;> rfl))
/-- The further calls of attacker and code, as one family. -/
def sort : (x : (S ⊕ C) ⊕ Q ⊕ C) → Prog ((S ⊕ Q) ⊕ C) (Two (Two B R) RC) (Two (Two B RC) (Two R RC) x)
  | .inl (.inl s) => call (R := Two (Two B R) RC) (.inl (.inl s)) | .inr (.inl x) => call (R := Two (Two B R) RC) (.inl (.inr x))
  | .inl (.inr c) | .inr (.inr c) => call (R := Two (Two B R) RC) (.inr c)
def belows (RC : C → Type) : (x : (S ⊕ C) ⊕ Q ⊕ C) → b.σ → Prog ((Q ⊕ C) ⊕ b.Z) (Two (Two R RC) b.V) (Two (Two B RC) (Two R RC) x × b.σ) :=
  below (b.beside RC)
theorem real_absorb (O : Env C RC) (p : Prog _ (Two (Two B RC) (Two R RC)) α) :
    absorb O ((b.beside RC).real p) = b.real (absorb O (p.via sort)) := by
  simp only [absorb, Bridge.real, via_bind, via_sample, via_map, via_serve, serve_via]
  congr 1; funext t; congr 2; funext x t
  rcases x with (s | c) | x | c
  · rfl
  · rfl
  · simp only [Bridge.beside, left, sort, serve_via, serve_call, Vrf.Absorb.host, serve_still, via_self, via_map, via_call]
  · rfl
theorem absorb_serve (O : Env C RC) (p : Prog _ (Two (Two B RC) (Two R RC)) α) (s t T) :
    ((p.serve (belows b RC) t).serve (keeps b.ζ) T).serve (Vrf.Absorb.host O) s = (fun r => (((r.1.1.1, r.1.2), r.2), r.1.1.2)) <$>
      (((p.via sort).serve (Vrf.Absorb.host O) s).serve (below b) t).serve (keeps b.ζ) T := by
  induction p using Prog.induction_do generalizing s t T with
  | hp a => rfl
  | hs β l f ih => simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih =>
    have : ((belows b RC x t).serve (keeps b.ζ) T).serve (Vrf.Absorb.host O) s = (fun r => (((r.1.1.1, r.1.2), r.2), r.1.1.2)) <$>
        (((sort x).serve (Vrf.Absorb.host O) s).serve (below b) t).serve (keeps b.ζ) T := by
      rcases x with (x | c) | x | c
      · refine (passes_back b.ζ (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) _ _ _).trans ?_
        simp only [sort, Vrf.Absorb.host, serve_map, serve_call, below, Functor.map_map]
      all_goals rfl
    simp only [via_bind, via_call, serve_seq, serve_call, this, bind_map_left, _root_.map_bind, ih]
theorem ideal_absorb (O : Env C RC) (p : Prog _ (Two (Two B RC) (Two R RC)) α) :
    absorb O ((b.beside RC).ideal p) = b.ideal (absorb O (p.via sort)) := by
  rw [ideal_eq, ideal_eq]
  show absorb O (aside b.ζ (Prod.fst <$> p.serve (belows b RC) b.start)) = _
  simp only [absorb, aside, serve_seq, serve_sample, serve_map, absorb_serve, bind_map_left, _root_.map_bind, Functor.map_map]
theorem beside : Beside := by
  intro S Q B R b
  refine ⟨fun C RC O E F ex α p => by rw [law_absorb, law_absorb, real_absorb, ideal_absorb, ex], fun G g α p => ?_⟩
  rw [Env.law_fixed, Env.law_fixed, ideal_eq]
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => cases x <;> exact ih _

/-! ## Counts -/
theorem calls_aside (ν : (z : Z) → PMF (V z)) {m : Q → Bool} {p : Prog _ (Two R V) α} {n} (h : Law.Calls (onBelow m) p n) :
    Law.Calls m (aside ν p) n := by
  refine Law.calls_map.2 (calls_serve (fun x T => ?_) h _)
  rcases x with x | z
  · exact calls_map_call _ _ le_rfl
  · simp only [keeps]; cases T z
    exacts [fun _ _ => trivial, trivial]
theorem calls_wide {m : Q ⊕ Z → Bool} {m' : (Q ⊕ C) ⊕ Z → Bool} (e₁ : ∀ x, m' (.inl (.inl x)) = m (.inl x))
    (e₂ : ∀ z, m' (.inr z) = m (.inr z)) {p : Prog _ (Two R V) α} {n} (h : Law.Calls m p n) : Law.Calls m' (p.via (wide RC)) n :=
  one_mul n ▸ Hop.calls_via h fun x => by
    cases x <;> exact Hop.calls_call _ (by simp [e₁, e₂])
theorem reads_wide {o : Q ⊕ Z → Bool} {a' o' : (Q ⊕ C) ⊕ Z → Bool} (a₁ : ∀ x, a' (.inl (.inl x))) (a₂ : ∀ z, a' (.inr z))
    (e₁ : ∀ x, o' (.inl (.inl x)) = o (.inl x)) (e₂ : ∀ z, o' (.inr z) = o (.inr z)) {p : Prog _ (Two R V) α} {n}
    (h : Reads all o p n) : Reads a' o' (p.via (wide RC)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact h
  | ask x k ih =>
    rcases x with x | z
    · exact ⟨a₁ x, e₁ x ▸ h.2.1, fun r => e₁ x ▸ ih r (h.2.2 r)⟩
    · exact ⟨a₂ z, e₂ z ▸ h.2.1, fun r => e₂ z ▸ ih r (h.2.2 r)⟩
theorem plain_iff {a : Q → Bool} {p : Prog Q R α} {n} (h : Reads a a p n) : Law.Plain a p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact h
  | ask x k ih =>
    obtain ⟨u, v, w⟩ := h
    rw [u] at v w
    exact ⟨u, v, fun r => ih r (w r)⟩
theorem caps_of_played {a : Q → Bool} {j q d h} {p : I → Prog Q R α} (u : Played a a j q d h p) :
    ∃ A : Attacker I Q R α, A.Caps a j q d h ∧ ∀ i, Same (p i) (A.shadow i) :=
  let ⟨A, m, e⟩ := u; ⟨A, ⟨m.1, fun i => (m.2 i).mono (fun _ => plain_iff) le_rfl le_rfl le_rfl⟩, e⟩
/-- The lift of a bridge's layer, for the marks a above and a' below. -/
theorem lift_layer [Nonempty α] [∀ s, Nonempty (B s)] {a : S → Bool} {a' : Q → Bool} (fin : ∀ x, a' x → Finite (R x)) {k j q d h}
    (pw : ∀ s t, a s → ∃ f, Reads (Sum.elim a' all) (onBelow a') f k ∧ b.back s t = (·, t) <$> f)
    (hw : ∀ s t, ¬ a s → Law.Calls (onBelow a') (b.back s t) 0) (A : Attacker I S B α) (u : A.Caps a j q d h) :
    ∃ A' : Attacker I Q R α, A'.Caps a' (j * k) q d (k * h) ∧ ∀ i, Same (b.layer.run A.shadow i) (A'.shadow i) := by
  have := layered I I S Q α α B R A.shadow b.layer a a a' a' j q d h k 0 0 0
    ((plays _ _ _ _ _ _ _ _ _ _).1 A a u (fun _ e => e) fun _ e => e) (.inr fin)
    (fun s t e => by rw [if_pos e]; exact pw s t e) (fun i => own_zero hw _ _) fun _ _ => trivial
  exact caps_of_played (by simpa only [zero_add] using this)

theorem lifts : Counts := by
  intro S Q B R b I α
  have mark : (onBelow all : Q ⊕ b.Z → Bool) = Sum.isLeft := funext fun x => by cases x <;> rfl
  have every : (Sum.elim all all : Q ⊕ b.Z → Bool) = all := funext fun x => by cases x <;> rfl
  refine ⟨fun m' m k A n c u i => calls_aside _ (Law.calls_map.2 ?_), fun C RC => ⟨fun m' m k c s t => ?_, fun m s t => ?_⟩,
    fun k l st => ⟨fun s t => ?_, fun C RC => ⟨fun s t e => ?_, fun A i => ?_, fun j q d h => ⟨fun A u => ?_, fun A u => ?_⟩⟩⟩⟩
  · exact calls_two (k := k) (w := 0) (fun s t => Law.calls_mono (c s t) (by cases m' s <;> simp)) (u i) (u i) _ |> (Law.calls_mono · (by simp))
  · rcases s with s | y
    · exact (congrArg (Law.Calls _ · _) (backs_inl b s t)).mpr (calls_wide (fun _ => rfl) (fun _ => rfl) (c s t))
    · exact calls_map_call _ _ le_rfl
  · rcases s with s | y
    · exact (congrArg (Law.Calls _ · _) (backs_inl b s t)).mpr
        (calls_wide (m := fun _ => false) (fun _ => rfl) (fun _ => rfl) (Quantum.Lifting.none_false _))
    · exact calls_map_call _ _ (show (m y).toNat ≤ if m y then 1 else 0 by cases m y <;> simp)
  · obtain ⟨f, u, -, e⟩ := st s t
    rw [e, mark]; exact Law.calls_map.2 u.calls
  · rcases s with s | y
    · obtain ⟨f, -, u, e⟩ := st s t
      refine ⟨f.via (wide RC), plain_iff (reads_wide (o := all) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (.of_plain u fun _ _ => rfl)), (backs_inl b s t).trans ?_⟩
      rw [e, via_map]; rfl
    · exact nomatch e
  · show Layer.Mine (b.beside RC).layer _ _ (A i) b.start 0
    generalize b.start = t
    induction A i with
    | ret a => trivial
    | draw l k ih => exact fun y _ => ih y
    | ask x k ih =>
      rcases x with x | c
      exacts [(if_pos rfl).mpr ih, (if_neg nofun).mpr ⟨le_rfl, ih⟩]
  · refine lift_layer b (fun _ _ => inferInstance) (fun s t _ => ?_) (fun _ _ e => absurd rfl e) A u
    obtain ⟨f, v, -, e⟩ := st s t
    exact ⟨f, by rw [mark, every]; exact v, e⟩
  · have (x : S ⊕ C) : Nonempty (Two B RC x) := by cases x <;> infer_instance
    refine lift_layer (b.beside RC) (fun x e => ?_) (fun s t e => ?_) (fun s t e => ?_) A u
    · cases x
      exacts [inferInstance, nomatch e]
    · rcases s with s | y
      · obtain ⟨f, v, -, e⟩ := st s t
        refine ⟨f.via (wide RC), reads_wide (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) v, (backs_inl b s t).trans ?_⟩
        rw [e, via_map]; rfl
      · exact nomatch e
    · rcases s with s | y
      exacts [absurd rfl e, calls_map_call _ _ le_rfl]
end VrfRefine.Raw.Proof
