import Vrf.Qrom.Proof.Counted.Reads
import Quantum.Proof.BuiltSame
import Common.Tools.Same
/-! # Enters and Closed -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Quantum
variable {Q G α β σ : Type} {R : Q → Type} {RG : G → Type} {S : Regs} {a o : Q → Bool} {j q d h : ℕ} {p : Prog Q R α}

theorem counted_tree {t : Tree S Q R α} {ψ} (hψ : mass ψ = 1) (c : t.Caps o (Reads a o · j) q d h) (e : Same p (t.shadow ψ)) :
    Counted a o j q d h p := ⟨⟨S, ψ, fun _ => t⟩, ⟨hψ, fun _ => c⟩, e⟩
theorem enters : Enters := by
  intro I Q α R A o j q d h c
  refine ⟨fun i a m ha hm => counted_tree c.1 ((caps_mark (c.2 i) hm).mono (fun _ u => .of_plain u ha) le_rfl le_rfl le_rfl)
    (.refl _), fun J G β _ RG w a m k n₁ n₂ n₃ i pw hf hl => ?_⟩
  have pw' : ∀ x s, o x → ∃ g, Reads a m g (if o x then k else 0) ∧ w.host x s = (·, s) <$> g := fun x s hx => by
    simpa only [hx, if_true] using pw x s hx
  have sv (f : Prog Q R A.S.V) (u : Law.Plain o f j) := Reads.served pw' (Reads.of_plain (m := o) u fun _ u => u)
  have live : ((A.inside w).tree i).Live m A.start (n₁ + (n₂ + (n₃ + k * h))) :=
    live_after (hf.imp fun y _ v => (live_serve pw hl (c.2 y.1) v).mono (Nat.le_add_left ..))
  have cut := Log.cutOff _ _ _ _ _ _ (Classical.arbitrary β) A.start (n₁ + n₂ + n₃ + k * h) _ (Reads a m · (j * k)) q d 0
    (live.mono (by omega)) (caps_after_none fun y => caps_serve _ (c.2 y.1) (fun f s u => (sv f u).2 s) _)
  refine counted_tree c.1 cut.2.2 (same_of_alike (.trans ?_ cut.1.symm))
  refine (congrArg (Alike _) (shadow_after (w.first i) _ A.start)).mpr ?_
  exact Alike.bind_right _ fun y => shadow_serve w.last (c.2 y.1) (fun f v => (sv f v).1) _ _

/-- Registers with one basis state. -/
def bare : Regs := { X := Unit, V := Unit, W := Unit, K := 0 }
theorem mass_bare : mass (S := bare) (fun _ => 1) = 1 := by
  have : Fintype.card bare.Basis = 1 := Fintype.card_eq_one_iff.2
    ⟨(Fin.elim0, Fin.elim0, ()), fun _ => Prod.ext (funext fun i => i.elim0) (Prod.ext (funext fun i => i.elim0) rfl)⟩
  simp [mass, this]
namespace Counted
theorem classical (u : Law.Calls o p h) : Counted a o 0 0 0 h p :=
  counted_tree (t := after p .ret) mass_bare (caps_after.2 ((Law.calls_iff.1 u).imp fun _ _ _ => trivial))
    (.of_eq ((shadow_after p .ret _).trans (bind_ret _)).symm)
theorem mono (c : Counted a o j q d h p) {j' q' d' h'} (hj : j ≤ j') (hq : q ≤ q') (hd : d ≤ d') (hh : h ≤ h') :
    Counted a o j' q' d' h' p :=
  let ⟨B, m, e⟩ := c; ⟨B, ⟨m.1, fun i => (m.2 i).mono (fun _ u => u.mono hj) hq hd hh⟩, e⟩
theorem same (c : Counted a o j q d h p) {p'} (u : Same p' p) : Counted a o j q d h p' :=
  let ⟨B, m, e⟩ := c; ⟨B, m, u.trans e⟩
theorem bind (c : Counted a o j q d h p) {f : α → Prog Q R β} {n} (hf : ∀ y, Law.Calls o (f y) n) :
    Counted a o j q d (h + n) (p >>= f) := by
  obtain ⟨B, m, e⟩ := c
  have := Lifting.around_meets B (fun _ : Unit => .ret ((), ())) (fun y _ => f y) m (n₁ := 0) (fun _ => trivial) fun y _ => hf y
  exact ⟨_, Nat.zero_add h ▸ this.1, (e.bind fun _ => .refl _).trans (this.2 ())⟩
theorem map (c : Counted a o j q d h p) (f : α → β) : Counted a o j q d h (f <$> p) := c.bind (n := 0) fun _ => trivial
theorem via (c : Counted a o j q d h p) {f : (x : Q) → Prog G RG (R x)} {a' o' k}
    (hf : ∀ x, Reads a' o' (f x) (if o x then k else 0)) : Counted a' o' (j * k) q d (k * h) (p.via f) := by
  obtain ⟨B, m, e⟩ := c
  refine counted_tree m.1 (caps_via hf (m.2 ())) (.trans (Prog.Same.via e f) (same_of_alike ?_))
  refine .trans ?_ (shadow_serve _ (m.2 ()) (fun g _ => stays_unit g) _ _)
  rw [serve_still, Law.map_bind]
  exact (congrArg (Alike _) (bind_ret _)).mpr (.refl _)
end Counted
theorem closed : Closed := fun _ _ _ _ _ _ => ⟨fun _ u => .classical u, fun _ _ _ _ c =>
  ⟨fun _ _ _ _ => c.mono, fun _ => c.same, fun _ _ _ => c.bind, fun _ _ _ _ _ _ => c.via⟩⟩
end Vrf.Qrom
