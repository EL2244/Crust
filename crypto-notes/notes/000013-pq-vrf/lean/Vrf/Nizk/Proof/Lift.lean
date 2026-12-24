import Vrf.Nizk.Proof.Counts
import Quantum.Lift.Statement.Lift
/-! # The hosts answer queries pointwise, so shadows of quantum adversaries lift -/
noncomputable section
namespace Vrf.Nizk
open Classical Common Function
variable {G S W Z P K U α σ : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} {q n m : ℕ}
section General
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
theorem pointwise_of_forwards {enc : (x : Q) → R x → U} {code : (y : Q') → R' y → U} (f : Quantum.Forwards o o' enc code h) :
    Law.Pointwise o o' 1 h := fun x s hx => by
  rcases f x s hx with ⟨r, e⟩ | ⟨y, g, a, e, _⟩
  · exact ⟨pure r, trivial, e⟩
  · exact ⟨g <$> call y, ⟨a, Nat.one_pos, fun _ => trivial⟩, e⟩
theorem forwards_nest {Q'' τ : Type} {R'' : Q'' → Type} {o'' : Q'' → Bool} {h' : (x : Q') → τ → Prog Q'' R'' (R' x × τ)}
    {enc : (x : Q) → R x → U} {mid : (y : Q') → R' y → U} {code : (y : Q'') → R'' y → U}
    (f : Quantum.Forwards o o' enc mid h) (f' : Quantum.Forwards o' o'' mid code h') :
    Quantum.Forwards o o'' enc code (Law.nest h h') := fun x s hx => by
  rcases f x s.1 hx with ⟨r, e⟩ | ⟨y, g, a, e, c⟩
  · exact .inl ⟨r, by simp [Law.nest, e]⟩
  · rcases f' y s.2 a with ⟨r, e'⟩ | ⟨y', g', a', e', c'⟩
    · exact .inl ⟨g r, by simp [Law.nest, e, e']⟩
    · exact .inr ⟨y', fun v => g (g' v), a', by simp [Law.nest, e, e'], fun v => (c _).trans (c' v)⟩
/-- The host's own calls, if a message of the kind `i` costs `k i`. -/
theorem own_sum {ι : Type} (I : Finset ι) (c : ι → Q → Bool) (k : ι → ℕ) (hc : ∀ i ∈ I, ∀ x, o x → c i x = false)
    (hh : ∀ x s, ¬ o x → Law.Calls o' (h x s) (∑ i ∈ I, k i * (c i x).toNat))
    {p : Prog Q R α} {j : ι → ℕ} (hp : ∀ i ∈ I, Law.Calls (c i) p (j i)) (s : σ) : Law.Own o o' h p s (∑ i ∈ I, k i * j i) := by
  induction p generalizing s j with
  | ret a => trivial
  | draw d f ih => exact fun b hb => ih b (fun i hi => hp i hi b hb) s
  | ask x f ih =>
    unfold Law.Own
    split
    · rename_i hx
      exact fun r => ih r (fun i hi => by simpa [hc i hi x hx] using (hp i hi).2 r) s
    · rename_i hx
      have e : ∑ i ∈ I, k i * j i = ∑ i ∈ I, k i * (c i x).toNat + ∑ i ∈ I, k i * (j i - (c i x).toNat) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i hi => by rw [← mul_add, Nat.add_sub_cancel' (hp i hi).1]
      exact Law.spends_of_calls (hh x s hx) (by omega) fun r l hl =>
        (ih r.1 (fun i hi => (hp i hi).2 r.1) r.2).mono (by omega)
end General

namespace System
variable (Γ : System rel V P K) (o : G → Bool) {code : (c : G ⊕ Z) → Two RG V c → U}
  {enc : (c : Ask G Z S W) → c.Reply RG V P → U} {mid : (c : Try G Z S P) → c.Reply RG V W K → U}
theorem real_forwards (e : ∀ g, enc (.other g) = code (.inl g)) (e' : ∀ z, enc (.hash z) = code (.inr z)) :
    Quantum.Forwards (Ask.oracle o) (Sum.elim o fun _ => true) enc code Γ.realHost := fun c L h => by
  cases c with
  | other g => exact .inr ⟨.inl g, id, h, rfl, congrFun (e g)⟩
  | hash z => exact .inr ⟨.inr z, id, rfl, rfl, congrFun (e' z)⟩
  | prove => cases h
theorem forget_forwards (e : ∀ g, enc (.other g) = mid (.other g)) (e' : ∀ z, enc (.hash z) = mid (.hash z)) :
    Quantum.Forwards (Ask.oracle o) (Try.oracle o) enc mid Γ.forgetHost := fun c L h => by
  cases c with
  | other g => exact .inr ⟨.other g, id, h, rfl, congrFun (e g)⟩
  | hash z => exact .inr ⟨.hash z, id, rfl, rfl, congrFun (e' z)⟩
  | prove => cases h
theorem ideal_forwards (e : ∀ g, mid (.other g) = code (.inl g)) (e' : ∀ z, mid (.hash z) = code (.inr z)) :
    Quantum.Forwards (Try.oracle o) (Sum.elim o fun _ => true) mid code (Γ.idealHost false) := fun c t h => by
  cases c with
  | other g => exact .inr ⟨.inl g, id, h, rfl, congrFun (e g)⟩
  | hash z =>
    simp only [idealHost, query]
    cases Γ.set t.sim z with
    | some v => exact .inl ⟨v, rfl⟩
    | none => exact .inr ⟨.inr z, id, rfl, rfl, congrFun (e' z)⟩
  | _ => cases h
theorem real_pointwise : Law.Pointwise (Ask.oracle o) (Sum.elim o fun _ => true) 1 (Γ.realHost (RG := RG)) :=
  pointwise_of_forwards (Γ.real_forwards o (enc := fun _ _ => ()) (code := fun _ _ => ()) (fun _ => rfl) fun _ => rfl)
theorem forget_pointwise : Law.Pointwise (Ask.oracle o) (Try.oracle o) 1 (Γ.forgetHost (RG := RG)) :=
  pointwise_of_forwards (Γ.forget_forwards o (enc := fun _ _ => ()) (mid := fun _ _ => ()) (fun _ => rfl) fun _ => rfl)
theorem ideal_pointwise : Law.Pointwise (Try.oracle o) (Sum.elim o fun _ => true) 1 (Γ.idealHost (RG := RG) false) :=
  pointwise_of_forwards (Γ.ideal_forwards o (mid := fun _ _ => ()) (code := fun _ _ => ()) (fun _ => rfl) fun _ => rfl)
theorem calls_own_all {p : Prog Z V α} (h : Law.Calls (fun _ => true) p n) :
    Law.Calls (Sum.elim o fun _ => true) (own p : World RG V α) n := calls_via_one (fun _ => Hop.calls_one _) h
variable {Γ} {t np nv ns : ℕ}
theorem Lawful.real_own (l : Γ.Lawful t np nv ns) {B : Asker RG V S W P α} (h : Law.Calls (· matches .prove ..) B n) (L) :
    Law.Own (Ask.oracle o) (Sum.elim o fun _ => true) Γ.realHost B L (np * n) := by
  simpa using own_sum (Finset.univ : Finset Unit) (fun _ => (· matches .prove ..)) (fun _ => np) (h := Γ.realHost)
    (o := Ask.oracle o) (o' := Sum.elim o fun _ => true) (j := fun _ => n) (fun _ _ c a => by cases c <;> simp_all [Ask.oracle])
    (fun c L a => by
      cases c with
      | other g => exact Law.calls_map.2 (Hop.calls_call _ (by simpa [Ask.oracle] using a))
      | hash z => exact absurd rfl a
      | prove s w =>
        simp only [realHost]; split
        · exact Law.calls_map.2 (by simpa using calls_own_all o (l.prove s w))
        · trivial) (fun _ _ => h) L
theorem forget_own (B : Asker RG V S W P α) (L) : Law.Own (Ask.oracle o) (Try.oracle o) Γ.forgetHost B L 0 := by
  simpa using own_sum (∅ : Finset Unit) (fun _ _ => false) (fun _ => 0) (h := Γ.forgetHost) (o := Ask.oracle o)
    (o' := Try.oracle o) (j := fun _ => 0) (by simp) (fun c L a => by
      cases c with
      | other g => exact Law.calls_map.2 (Hop.calls_call _ (by simpa [Ask.oracle, Try.oracle] using a))
      | hash z => exact absurd rfl a
      | prove s w =>
        simp only [forgetHost]; split
        · exact Law.calls_map.2 (Hop.calls_call _ le_rfl)
        · trivial) (p := B) (by simp) L
theorem Lawful.ideal_own (l : Γ.Lawful t np nv ns) {X : Trier RG V S W P K α} (h : Law.Calls (· matches .simulate _) X n)
    (h' : Law.Calls (· matches .check ..) X m) (u) :
    Law.Own (Try.oracle o) (Sum.elim o fun _ => true) (Γ.idealHost false) X u (ns * n + nv * m) := by
  simpa using own_sum (Finset.univ : Finset (Fin 2)) ![(· matches .simulate _), (· matches .check ..)] ![ns, nv]
    (h := Γ.idealHost false) (o := Try.oracle o) (o' := Sum.elim o fun _ => true) (j := ![n, m])
    (fun i _ c a => by fin_cases i <;> cases c <;> simp_all [Try.oracle]) (fun c u a => by
      cases c with
      | other g => exact Law.calls_map.2 (Hop.calls_call _ (by simpa [Try.oracle] using a))
      | hash z => exact absurd rfl a
      | simulate s => exact Law.calls_map.2 (calls_own_all o (by simpa using calls_record (l.simulate s _) _))
      | check s π =>
        exact Law.calls_map.2 (calls_own_all o (by
          simpa using calls_serve_one (k := 1) (fun z u => Γ.calls_query false z u) (l.verify s π) u))
      | guesses => trivial) (p := X) (fun i _ => by fin_cases i; exacts [h, h']) u
end System
end Vrf.Nizk
