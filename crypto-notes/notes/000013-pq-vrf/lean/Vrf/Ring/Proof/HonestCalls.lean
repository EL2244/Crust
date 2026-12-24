import Vrf.Ring.Statement.CountsHonest
import Vrf.Ring.Proof.Calls
import Vrf.Ring.Proof.HonestHide
import Vrf.Ring.Proof.HonestClaim
/-! # Counts of calls beside honest members: tools -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {o' c₁ c₂ c₃ c₄ : _ → Bool} {k₁ k₂ k₃ k₄ m₁ m₂ m₃ m₄ : ℕ}
theorem calls_via_four {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, (g x).Calls o'
    (k₁ * (c₁ x).toNat + k₂ * (c₂ x).toNat + k₃ * (c₃ x).toNat + k₄ * (c₄ x).toNat)) {p : Prog Q R α}
    (h₁ : p.Calls c₁ m₁) (h₂ : p.Calls c₂ m₂) (h₃ : p.Calls c₃ m₃) (h₄ : p.Calls c₄ m₄) :
    (p.via g).Calls o' (k₁ * m₁ + k₂ * m₂ + k₃ * m₃ + k₄ * m₄) := by
  have := Prog.Calls.serve_sum (o' := o') Finset.univ ![c₁, c₂, c₃, c₄] ![k₁, k₂, k₃, k₄] (h := fun x (s : Unit) => (·, s) <$> g x)
    (fun x s => by simpa [Fin.sum_univ_four] using (hg x).map) (p := p) (m := ![m₁, m₂, m₃, m₄])
    (fun i _ => by fin_cases i <;> assumption) ()
  rw [serve_still] at this
  simpa [Fin.sum_univ_four] using this.of_map
theorem calls_via_pair {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, (g x).Calls o' ((c₁ x).toNat + k₂ * (c₂ x).toNat))
    {p : Prog Q R α} (h₁ : p.Calls c₁ m₁) (h₂ : p.Calls c₂ m₂) : (p.via g).Calls o' (m₁ + k₂ * m₂) := by
  simpa using calls_via_four (k₁ := 1) (k₃ := 0) (k₄ := 0) (by simpa using hg) h₁ h₂ h₁ h₁
theorem calls_via_none {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, (g x).Calls o' 0) (p : Prog Q R α) (m : ℕ) :
    (p.via g).Calls o' m := calls_via (o := fun _ => false) hg (Prog.Calls.none p m)
theorem calls_plain {o : Q → Bool} {p : Prog Q R α} {m : ℕ} (n : NoDraw p) (h : Law.Calls o p m) : p.Calls o m := by
  induction p generalizing m with
  | ret a => trivial
  | draw _ _ _ => exact n.elim
  | ask x k ih => exact ⟨h.1, fun r => ih r (n r) (h.2 r)⟩
/-- A size of the state that grows by at most `k₁` and `k₂` at marked calls. -/
theorem leaves_grows {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (μ : σ → ℕ)
    (hh : ∀ x s, Leaves (fun r => μ r.2 ≤ μ s + (k₁ * (c₁ x).toNat + k₂ * (c₂ x).toNat)) (h x s)) {p : Prog Q R α}
    (h₁ : p.Calls c₁ m₁) (h₂ : p.Calls c₂ m₂) (s : σ) : Leaves (fun r => μ r.2 ≤ μ s + (k₁ * m₁ + k₂ * m₂)) (p.serve h s) := by
  induction p generalizing s m₁ m₂ with
  | ret a => exact Nat.le_add_right ..
  | draw _ k ih => exact fun b => ih b (h₁ b) (h₂ b) s
  | ask x k ih =>
    refine leaves_bind (hh x s) fun r hr => leaves_mono (ih r.1 (h₁.2 _) (h₂.2 _) r.2) fun y hy => ?_
    have e₁ := Nat.mul_sub k₁ m₁ (c₁ x).toNat; have e₂ := Nat.mul_sub k₂ m₂ (c₂ x).toNat
    have := Nat.mul_le_mul_left k₁ h₁.1; have := Nat.mul_le_mul_left k₂ h₂.1
    omega
end
section
variable {G S Z P : Type}
def tHash : Try G Z S P → Bool | .hash _ => true | _ => false
def tSim : Try G Z S P → Bool | .simulate _ => true | _ => false
def tCheck : Try G Z S P → Bool | .check .. => true | _ => false
def tOther (o : G → Bool) : Try G Z S P → Bool | .other g => o g | _ => false
end
/-- The list of queries grows by one at a query and by the verifier's calls at a check. -/
theorem leaves_asked {G S W Z P K α : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} {Γ : System rel V P K}
    {t np nv ns h m : ℕ} (l : Γ.Lawful t np nv ns) {X : Trier RG V S W P K α} (h₁ : X.Calls tHash h)
    (h₂ : X.Calls tCheck m) : Leaves (fun r => r.2.asked.length ≤ h + nv * m) (Γ.ideal true X) := by
  have q (z u) : Leaves (fun r => r.2.asked.length ≤ u.asked.length + 1) (Γ.query true z u) := by
    unfold System.query; split
    · exact le_rfl
    · exact fun _ => le_rfl
  refine leaves_mono (leaves_grows (k₁ := 1) (k₂ := nv) (·.asked.length) (fun c u => ?_) h₁ h₂ _) fun r hr => by simpa using hr
  cases c with
  | other g => exact fun _ => Nat.le_add_right ..
  | hash z => exact leaves_via (q z u) _
  | simulate s => exact leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => Nat.le_add_right ..
  | check s π =>
    have := calls_plain (l.plain s π) (l.verify s π)
    refine leaves_map (leaves_via (leaves_grows (k₁ := 1) (k₂ := 0) (·.asked.length) (fun z u => q z u) this this u) _) fun r hr => ?_
    simpa [tHash, tCheck] using hr
  | guesses => exact Nat.le_add_right ..
namespace Scheme
variable {W : Ideal.World} {K X M V Y α : Type} (S : Scheme W K X M V) {U : ℕ} {o : W.Z → Bool} {f i w r p t np nv ns a h v n : ℕ}
/-- A mark on the calls of the simulated world, with what each kind of call costs under it. -/
structure Mark (o : W.Z → Bool) (cv ch cs cc : ℕ) (m : Try (W.Z ⊕ Fin U × Option X) S.Z (S.St × S.C) S.Pf → Bool) : Prop where
  world : ∀ z, m (.other (.inl z)) → o z
  value : ∀ e, (m (.other (.inr e))).toNat ≤ cv
  hash : ∀ z, (m (.hash z)).toNat ≤ ch
  simulate : ∀ s, (m (.simulate s)).toNat ≤ cs
  check : ∀ s π, (m (.check s π)).toNat ≤ cc
variable {S} {cv ch cs cc : ℕ} {m}
theorem Mark.simulated (k : S.Mark o cv ch cs cc m) (hi : ∀ s, (S.inst s).prog.Calls o i) (hp : S.PathCost o p)
    {A : S.Attacker U α} (c : A.Fits o a h v n) : (S.simulated A).Calls m (U * cv + (a + ch * h + cv * v + (p + cv + i + cs) * n)) := by
  refine (Prog.Calls.each (o := m) (f := fun i => S.further (RE := Vals U X V) (i, none)) fun j =>
    (Prog.Calls.call _).mono (k.value (j, none))).bind fun pk => Prog.Calls.map ?_
  have := calls_via_four (o' := m) (k₁ := 1) (k₂ := ch) (k₃ := cv) (k₄ := p + cv + i + cs) (g := S.shadow pk) (fun x => ?_)
    (c.world pk) (c.hash pk) (c.value pk) (c.prove pk)
  · simpa using this
  cases x <;> simp only [Ask.onWorld, Ask.onHash, Ask.onValue, Ask.onProve, Bool.toNat_false, Bool.toNat_true, mul_zero, add_zero,
    zero_add, mul_one, one_mul]
  · exact S.calls_pub k.world (Prog.Calls.call _)
  · exact (Prog.Calls.call _).mono (k.hash _)
  · exact (Prog.Calls.call _).mono (k.value _)
  · refine (S.calls_pub k.world (hp ..)).bind_le (b := cv + (i + cs)) (fun _ => Prog.Calls.ite ?_ trivial) (by omega)
    exact ((Prog.Calls.call _).mono (k.value _)).bind fun _ => (S.calls_pub k.world (hi _)).bind fun _ =>
      ((Prog.Calls.call _).mono (k.simulate _)).map
theorem Mark.checked (k : S.Mark o cv ch cs cc m) (hi : ∀ s, (S.inst s).prog.Calls o i) (hf : ∀ k a, (S.F k a).prog.Calls o f)
    (s π) : (S.check (RE := Vals U X V) s π).Calls m (i + (cc + f)) := by
  refine (S.calls_pub k.world (hi _)).bind fun _ => ((Prog.Calls.call _).mono (k.check ..)).bind fun r => ?_
  split
  · trivial
  · exact Prog.Calls.ite (S.calls_pub k.world (hf ..)).map trivial
theorem Attacker.Fits.blank {A : S.Attacker U α} (c : A.Fits o a h v n) : A.Fits (fun _ => false) 0 h v n :=
  ⟨fun pk => (Prog.Calls.none _ 0).of_le fun x => by cases x <;> simp [Ask.onWorld], c.hash, c.value, c.prove⟩
theorem costs_blank (S : Scheme W K X M V) : S.Costs (fun _ => false) 0 0 0 0 :=
  ⟨fun _ _ => .none _ _, fun _ => .none _ _, fun _ _ _ => .none _ _, fun _ => .none _ _⟩
theorem path_blank (S : Scheme W K X M V) : S.PathCost (fun _ => false) 0 := fun _ _ _ => .none _ _
/-- The guesses at the end of a run cost one evaluation each. -/
theorem calls_opened {β : Type} (l : S.Γ.Lawful t np nv ns) (hf : ∀ k a, (S.F k a).prog.Calls o f) {P : S.Sim _ (Vals U X V) α}
    {N c : ℕ} (h₀ : P.Calls (tOther (Sum.elim o fun _ => true)) N) (h₁ : P.Calls tHash h)
    (h₂ : P.Calls tCheck c) (pk : α → Fin U → V) (g : α → Prop → β) :
    (S.inside true (P >>= fun r => g r <$> S.opened (pk r))).Calls (Sum.elim o fun _ => true) (N + t * (h + nv * c) * f) := by
  have step (x u) : (S.Γ.idealHost (RG := Two W.R (Vals U X V)) true x u).Calls
      (Sum.elim (Sum.elim o fun _ => true) fun _ => false) (tOther (Sum.elim o fun _ => true) x).toNat := by
    cases x
    · exact (Prog.Calls.call _).map
    · exact calls_own ..
    · exact (calls_own ..).map
    · exact (calls_own ..).map
    · trivial
  refine calls_aside _ (Prog.Calls.map ?_)
  rw [System.ideal, serve_seq]
  refine calls_bind_upto (calls_serve step h₀ _) (leaves_asked l h₁ h₂) fun r hr => ?_
  rw [serve_map, opened, serve_seq, serve_call]
  refine Prog.Calls.map (calls_serve step (Prog.Calls.map (calls_forEach (fun x _ => S.calls_pub (fun _ h => h) (hf ..)) ?_)) _)
  rw [List.length_flatMap]
  refine (List.sum_le_card_nsmul _ t fun x hx => ?_).trans ?_
  · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx; exact l.guesses ..
  · rw [List.length_map, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ hr
end Scheme
end Vrf.Ring
